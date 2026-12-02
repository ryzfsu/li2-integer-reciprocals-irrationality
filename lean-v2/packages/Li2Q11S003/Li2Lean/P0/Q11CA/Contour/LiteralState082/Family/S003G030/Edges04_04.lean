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
def q11EdgeS003G030082P04U : Rat := ((495642338945643731 : Rat) / 316118710728845000)
def q11EdgeS003G030082P04LogArgument : Rat := ((263174089532464886007439862604600361 : Rat) / 99931039272867182911115034025000000)
def q11EdgeS003G030082P04AtanArgument : Rat := ((495642338945643731 : Rat) / 132335790234375000)
theorem q11EdgeS003G030082P04U_exact : q11EdgeS003G030082X - pinnedEdge 4 = q11EdgeS003G030082P04U := by
  have hBridge1 : q11EdgeS003G030082X = N3.frac (732731371992277481) (316118710728845000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((732731371992277481 : Int) * 32 - (24 : Int) * 316118710728845000) * (316118710728845000 : Int) = (495642338945643731 : Int) * 316118710728845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G030082X - pinnedEdge 4) = N3.frac (495642338945643731) (316118710728845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G030082P04U = N3.frac (495642338945643731) (316118710728845000) := rfl
  have hInt9 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (495642338945643731 : Int) * 316118710728845000 = (495642338945643731 : Int) * 316118710728845000 := rfl
  have hBridge12 : (q11EdgeS003G030082X - pinnedEdge 4) = q11EdgeS003G030082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G030082P04LogArgument_exact : q11EdgeS003G030082P04U ^ 2 + q11EdgeS003G030082Y ^ 2 = q11EdgeS003G030082P04LogArgument := by
  have hBridge1 : q11EdgeS003G030082P04U = N3.frac (495642338945643731) (316118710728845000) := rfl
  have hInt2 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (495642338945643731 : Int) * (495642338945643731 : Int) * (99931039272867182911115034025000000 : Int) = (245661328155508384390008221979600361 : Int) * 316118710728845000 * 316118710728845000 := rfl
  have hBridge6 : (q11EdgeS003G030082P04U * q11EdgeS003G030082P04U) = N3.frac (245661328155508384390008221979600361) (99931039272867182911115034025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P04U ^ 2) = (q11EdgeS003G030082P04U * q11EdgeS003G030082P04U) := pow_two q11EdgeS003G030082P04U
  have hBridge8 : (q11EdgeS003G030082P04U ^ 2) = N3.frac (245661328155508384390008221979600361) (99931039272867182911115034025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((245661328155508384390008221979600361 : Int) * 3997241570914687316444601361 + (700510455078260064697265625 : Int) * 99931039272867182911115034025000000) * (99931039272867182911115034025000000 : Int) = (263174089532464886007439862604600361 : Int) * 99931039272867182911115034025000000 * 3997241570914687316444601361 := rfl
  have hBridge21 : ((q11EdgeS003G030082P04U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = N3.frac (263174089532464886007439862604600361) (99931039272867182911115034025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G030082P04LogArgument = N3.frac (263174089532464886007439862604600361) (99931039272867182911115034025000000) := rfl
  have hInt23 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (263174089532464886007439862604600361 : Int) * 99931039272867182911115034025000000 = (263174089532464886007439862604600361 : Int) * 99931039272867182911115034025000000 := rfl
  have hBridge26 : ((q11EdgeS003G030082P04U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = q11EdgeS003G030082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G030082P04AtanArgument_exact : q11EdgeS003G030082P04U / q11EdgeS003G030082Y = q11EdgeS003G030082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G030082P04U = N3.frac (495642338945643731) (316118710728845000) := rfl
  have hBridge2 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26467158046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (495642338945643731 : Int) * 63223742145769 * (132335790234375000 : Int) = (495642338945643731 : Int) * 316118710728845000 * (26467158046875 : Int) := rfl
  have hBridge8 : (q11EdgeS003G030082P04U / q11EdgeS003G030082Y) = N3.frac (495642338945643731) (132335790234375000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G030082P04AtanArgument = N3.frac (495642338945643731) (132335790234375000) := rfl
  have hInt10 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (495642338945643731 : Int) * 132335790234375000 = (495642338945643731 : Int) * 132335790234375000 := rfl
  have hBridge13 : (q11EdgeS003G030082P04U / q11EdgeS003G030082Y) = q11EdgeS003G030082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G030082P04LogK : Int := 1
def q11EdgeS003G030082P04LogDown : Rat := ((1447813280417 : Rat) / 1099511627776)
def q11EdgeS003G030082P04LogUp : Rat := ((723906640209 : Rat) / 549755813888)
def q11EdgeS003G030082P04LogY : Rat := ((348301652641 : Rat) / 2547324908193)
theorem q11EdgeS003G030082P04LogK_exact : logRed q11EdgeS003G030082P04LogArgument = q11EdgeS003G030082P04LogK := by
  have hBridge1 : q11EdgeS003G030082P04LogArgument = N3.frac (263174089532464886007439862604600361) (99931039272867182911115034025000000) := rfl
  have hInt2 : (99931039272867182911115034025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (37155828498909885507420681635433241 : Int) * 263174089532464886007439862604600361 + (-97851992806003177636139625043461036 : Int) * 99931039272867182911115034025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G030082P04LogArgument.num = (263174089532464886007439862604600361 : Int) ∧ q11EdgeS003G030082P04LogArgument.den = (99931039272867182911115034025000000 : Nat) := N3.canonical hInt2 (37155828498909885507420681635433241) (-97851992806003177636139625043461036) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 117 ≤ 263174089532464886007439862604600361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (263174089532464886007439862604600361 : Nat) < 2 ^ (117 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 263174089532464886007439862604600361 = 117 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 116 ≤ 99931039272867182911115034025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99931039272867182911115034025000000 : Nat) < 2 ^ (116 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99931039272867182911115034025000000 = 116 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (199862078545734365822230068050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263174089532464886007439862604600361 : Int) * 1 * (199862078545734365822230068050000000 : Int) = (263174089532464886007439862604600361 : Int) * 99931039272867182911115034025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G030082P04LogArgument / pow2z (1 : Int)) = N3.frac (263174089532464886007439862604600361) (199862078545734365822230068050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (199862078545734365822230068050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199862078545734365822230068049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (263174089532464886007439862604600361 : Int) * 3 ≤ (4 : Int) * 199862078545734365822230068050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9926045585542805266600684386198917 rfl
  have hBridge42 : (q11EdgeS003G030082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (199862078545734365822230068050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199862078545734365822230068049999999 rfl
  have hInt45 : (2 : Int) * 199862078545734365822230068050000000 ≤ (263174089532464886007439862604600361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 389798111505925926377859451713801083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G030082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (117 : Int) - 116 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G030082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G030082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 263174089532464886007439862604600361 : Int) - (Nat.log2 99931039272867182911115034025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G030082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G030082P04LogDown_exact : rdn (q11EdgeS003G030082P04LogArgument / pow2z q11EdgeS003G030082P04LogK) = q11EdgeS003G030082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G030082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G030082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G030082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P04LogArgument = N3.frac (263174089532464886007439862604600361) (99931039272867182911115034025000000) := rfl
  have hInt10 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (199862078545734365822230068050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (263174089532464886007439862604600361 : Int) * 1 * (199862078545734365822230068050000000 : Int) = (263174089532464886007439862604600361 : Int) * 99931039272867182911115034025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P04LogArgument / pow2z q11EdgeS003G030082P04LogK) = N3.frac (263174089532464886007439862604600361) (199862078545734365822230068050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (199862078545734365822230068050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1447813280417 : Int) * 199862078545734365822230068050000000 ≤ (263174089532464886007439862604600361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47440668228446692850291612217227136 rfl
  have hInt18 : (263174089532464886007439862604600361 : Int) * 1099511627776 < ((1447813280417 : Int)+1) * 199862078545734365822230068050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152421410317287672971938455832772863 rfl
  have hBridge19 : (rdn (q11EdgeS003G030082P04LogArgument / pow2z q11EdgeS003G030082P04LogK)) = N3.frac (1447813280417) 1099511627776 := root129_rdn_cert (1447813280417 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G030082P04LogDown = N3.frac (1447813280417) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1447813280417 : Int) * 1099511627776 = (1447813280417 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G030082P04LogArgument / pow2z q11EdgeS003G030082P04LogK)) = q11EdgeS003G030082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G030082P04LogUp_exact : rup (q11EdgeS003G030082P04LogArgument / pow2z q11EdgeS003G030082P04LogK) = q11EdgeS003G030082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G030082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G030082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G030082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P04LogArgument = N3.frac (263174089532464886007439862604600361) (99931039272867182911115034025000000) := rfl
  have hInt10 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (199862078545734365822230068050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (263174089532464886007439862604600361 : Int) * 1 * (199862078545734365822230068050000000 : Int) = (263174089532464886007439862604600361 : Int) * 99931039272867182911115034025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P04LogArgument / pow2z q11EdgeS003G030082P04LogK) = N3.frac (263174089532464886007439862604600361) (199862078545734365822230068050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (199862078545734365822230068050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1447813280418 : Int)-1) * 199862078545734365822230068050000000 < (263174089532464886007439862604600361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47440668228446692850291612217227135 rfl
  have hInt18 : (263174089532464886007439862604600361 : Int) * 1099511627776 ≤ (1447813280418 : Int) * 199862078545734365822230068050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152421410317287672971938455832772864 rfl
  have hBridge19 : (rup (q11EdgeS003G030082P04LogArgument / pow2z q11EdgeS003G030082P04LogK)) = N3.frac (1447813280418) 1099511627776 := root129_rup_cert (1447813280418 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G030082P04LogUp = N3.frac (723906640209) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1447813280418 : Int) * 549755813888 = (723906640209 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G030082P04LogArgument / pow2z q11EdgeS003G030082P04LogK)) = q11EdgeS003G030082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G030082P04LogY_exact : logCoordinate q11EdgeS003G030082P04LogDown = q11EdgeS003G030082P04LogY := by
  have hBridge1 : q11EdgeS003G030082P04LogDown = N3.frac (1447813280417) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1447813280417 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (348301652641 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G030082P04LogDown - (1 : Rat)) = N3.frac (348301652641) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1447813280417 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2547324908193 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G030082P04LogDown + (1 : Rat)) = N3.frac (2547324908193) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (348301652641 : Int) * 1099511627776 * (2547324908193 : Int) = (348301652641 : Int) * 1099511627776 * (2547324908193 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G030082P04LogDown - (1 : Rat)) / (q11EdgeS003G030082P04LogDown + (1 : Rat))) = N3.frac (348301652641) (2547324908193) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G030082P04LogDown = ((q11EdgeS003G030082P04LogDown - (1 : Rat)) / (q11EdgeS003G030082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G030082P04LogDown = N3.frac (348301652641) (2547324908193) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G030082P04LogY = N3.frac (348301652641) (2547324908193) := rfl
  have hInt23 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (348301652641 : Int) * 2547324908193 = (348301652641 : Int) * 2547324908193 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G030082P04LogDown = q11EdgeS003G030082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G030082P04LogH0 : Rat := ((1485633083463464723266743159463997033470784750948700765585313055354407842906431230166085316836827531675250653216739845961864196 : Rat) / 1476328137446608454043320596196707559522738864528788307179296950088503465531993179024272849039575312239160138886845885619326955)
def q11EdgeS003G030082P04LogH1 : Rat := ((76701311095777525771617217826472977815349918478192245474269953615139321824508589901625401280020409561 : Rat) / 227517188632096533311252469826223714188995940769298913640919849088855109767933776640027902578644746795)
def q11EdgeS003G030082P04LogH2 : Rat := ((7107571470311888527754514427533053720315613800714005929274738850618034013216 : Rat) / 35062713911679440918178899063384223244336660384145492823373532664272588366955)
def q11EdgeS003G030082P04LogH3 : Rat := ((156665604427296784111132865150280188821185982664765 : Rat) / 1080704200191444093102030989450037588157853683141359)
def q11EdgeS003G030082P04LogH4 : Rat := ((2684049349555455594972284 : Rat) / 23792502022301744887925913)
def q11EdgeS003G030082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082P04LogP1 : Rat := ((121314041232451822274881 : Rat) / 6488864187900475878525249)
def q11EdgeS003G030082P04LogP2 : Rat := ((14717096600149020849993103487154862641923564161 : Rat) / 42105358449017302328650558030520944993163130512001)
def q11EdgeS003G030082P04LogP3 : Rat := ((1785390463772454844806013804800396573182339278421166472832942582139841 : Rat) / 273215952558541098063731681013383557748077873123211632389923631150176013249)
def q11EdgeS003G030082P04LogP4 : Rat := ((216592932338117868489547433922242612373428218134424718677181015727378204866063789161483633921 : Rat) / 1772861210120232727100668596048496474199968369630900625773401421471598257931951506285931708405024001)
def q11EdgeS003G030082P04LogP5 : Rat := ((26275763924324078774629065885473597868342367921539649056397792313729762391969975815314823276920388117615236837838401 : Rat) / 11503855616467078862675225424909409554722640502821727068929586624066260770379167628760567654853833601863585497819578329501249)
def q11EdgeS003G030082P04LogP6 : Rat := ((3187619108129621395626290751538226193102792041127113367557515994098285110115464149458960762557039414253996368040203434363689771238479505281 : Rat) / 74646956732470979989183774027502957127839881795294278435530943430955137184627729779222475420169855207411602570662364242664338508861209193363823536001)
theorem q11EdgeS003G030082P04LogH6_exact : hsum (q11EdgeS003G030082P04LogY ^ 2) 6 0 = q11EdgeS003G030082P04LogH6 := by
  have hBridge1 : q11EdgeS003G030082P04LogY = N3.frac (348301652641) (2547324908193) := rfl
  have hInt2 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (348301652641 : Int) * (348301652641 : Int) * (6488864187900475878525249 : Int) = (121314041232451822274881 : Int) * 2547324908193 * 2547324908193 := rfl
  have hBridge6 : (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogY) = N3.frac (121314041232451822274881) (6488864187900475878525249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P04LogY ^ 2) = (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogY) := pow_two q11EdgeS003G030082P04LogY
  have hBridge8 : (q11EdgeS003G030082P04LogY ^ 2) = N3.frac (121314041232451822274881) (6488864187900475878525249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G030082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G030082P04LogH5_exact : hsum (q11EdgeS003G030082P04LogY ^ 2) 5 1 = q11EdgeS003G030082P04LogH5 := by
  have hBridge1 : q11EdgeS003G030082P04LogY = N3.frac (348301652641) (2547324908193) := rfl
  have hInt2 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (348301652641 : Int) * (348301652641 : Int) * (6488864187900475878525249 : Int) = (121314041232451822274881 : Int) * 2547324908193 * 2547324908193 := rfl
  have hBridge6 : (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogY) = N3.frac (121314041232451822274881) (6488864187900475878525249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P04LogY ^ 2) = (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogY) := pow_two q11EdgeS003G030082P04LogY
  have hBridge8 : (q11EdgeS003G030082P04LogY ^ 2) = N3.frac (121314041232451822274881) (6488864187900475878525249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121314041232451822274881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6488864187900475878525249 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G030082P04LogY ^ 2) * q11EdgeS003G030082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082P04LogY ^ 2) * q11EdgeS003G030082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082P04LogY ^ 2) * q11EdgeS003G030082P04LogH6)) = q11EdgeS003G030082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P04LogY ^ 2) 5 0 q11EdgeS003G030082P04LogH6 q11EdgeS003G030082P04LogH5 q11EdgeS003G030082P04LogH6_exact hBridge32
theorem q11EdgeS003G030082P04LogH4_exact : hsum (q11EdgeS003G030082P04LogY ^ 2) 4 2 = q11EdgeS003G030082P04LogH4 := by
  have hBridge1 : q11EdgeS003G030082P04LogY = N3.frac (348301652641) (2547324908193) := rfl
  have hInt2 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (348301652641 : Int) * (348301652641 : Int) * (6488864187900475878525249 : Int) = (121314041232451822274881 : Int) * 2547324908193 * 2547324908193 := rfl
  have hBridge6 : (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogY) = N3.frac (121314041232451822274881) (6488864187900475878525249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P04LogY ^ 2) = (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogY) := pow_two q11EdgeS003G030082P04LogY
  have hBridge8 : (q11EdgeS003G030082P04LogY ^ 2) = N3.frac (121314041232451822274881) (6488864187900475878525249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P04LogH4 = N3.frac (2684049349555455594972284) (23792502022301744887925913) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71377506066905234663777739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121314041232451822274881 : Int) * (1 : Int) * (71377506066905234663777739 : Int) = (121314041232451822274881 : Int) * 6488864187900475878525249 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G030082P04LogY ^ 2) * q11EdgeS003G030082P04LogH5) = N3.frac (121314041232451822274881) (71377506066905234663777739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71377506066905234663777739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23792502022301744887925913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71377506066905234663777739 + (121314041232451822274881 : Int) * 9) * (23792502022301744887925913 : Int) = (2684049349555455594972284 : Int) * 9 * 71377506066905234663777739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082P04LogY ^ 2) * q11EdgeS003G030082P04LogH5)) = N3.frac (2684049349555455594972284) (23792502022301744887925913) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23792502022301744887925913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23792502022301744887925913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2684049349555455594972284 : Int) * 23792502022301744887925913 = (2684049349555455594972284 : Int) * 23792502022301744887925913 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082P04LogY ^ 2) * q11EdgeS003G030082P04LogH5)) = q11EdgeS003G030082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P04LogY ^ 2) 4 1 q11EdgeS003G030082P04LogH5 q11EdgeS003G030082P04LogH4 q11EdgeS003G030082P04LogH5_exact hBridge32
theorem q11EdgeS003G030082P04LogH3_exact : hsum (q11EdgeS003G030082P04LogY ^ 2) 3 3 = q11EdgeS003G030082P04LogH3 := by
  have hBridge1 : q11EdgeS003G030082P04LogY = N3.frac (348301652641) (2547324908193) := rfl
  have hInt2 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (348301652641 : Int) * (348301652641 : Int) * (6488864187900475878525249 : Int) = (121314041232451822274881 : Int) * 2547324908193 * 2547324908193 := rfl
  have hBridge6 : (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogY) = N3.frac (121314041232451822274881) (6488864187900475878525249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P04LogY ^ 2) = (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogY) := pow_two q11EdgeS003G030082P04LogY
  have hBridge8 : (q11EdgeS003G030082P04LogY ^ 2) = N3.frac (121314041232451822274881) (6488864187900475878525249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P04LogH3 = N3.frac (156665604427296784111132865150280188821185982664765) (1080704200191444093102030989450037588157853683141359) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P04LogH4 = N3.frac (2684049349555455594972284) (23792502022301744887925913) := rfl
  have hInt19 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23792502022301744887925913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (154386314313063441871718712778576798308264811877337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121314041232451822274881 : Int) * (2684049349555455594972284 : Int) * (154386314313063441871718712778576798308264811877337 : Int) = (325612873461906034202021767386198644703024398204 : Int) * 6488864187900475878525249 * 23792502022301744887925913 := rfl
  have hBridge23 : ((q11EdgeS003G030082P04LogY ^ 2) * q11EdgeS003G030082P04LogH4) = N3.frac (325612873461906034202021767386198644703024398204) (154386314313063441871718712778576798308264811877337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (154386314313063441871718712778576798308264811877337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1080704200191444093102030989450037588157853683141359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 154386314313063441871718712778576798308264811877337 + (325612873461906034202021767386198644703024398204 : Int) * 7) * (1080704200191444093102030989450037588157853683141359 : Int) = (156665604427296784111132865150280188821185982664765 : Int) * 7 * 154386314313063441871718712778576798308264811877337 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082P04LogY ^ 2) * q11EdgeS003G030082P04LogH4)) = N3.frac (156665604427296784111132865150280188821185982664765) (1080704200191444093102030989450037588157853683141359) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1080704200191444093102030989450037588157853683141359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1080704200191444093102030989450037588157853683141359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (156665604427296784111132865150280188821185982664765 : Int) * 1080704200191444093102030989450037588157853683141359 = (156665604427296784111132865150280188821185982664765 : Int) * 1080704200191444093102030989450037588157853683141359 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082P04LogY ^ 2) * q11EdgeS003G030082P04LogH4)) = q11EdgeS003G030082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P04LogY ^ 2) 3 2 q11EdgeS003G030082P04LogH4 q11EdgeS003G030082P04LogH3 q11EdgeS003G030082P04LogH4_exact hBridge32
theorem q11EdgeS003G030082P04LogH2_exact : hsum (q11EdgeS003G030082P04LogY ^ 2) 2 4 = q11EdgeS003G030082P04LogH2 := by
  have hBridge1 : q11EdgeS003G030082P04LogY = N3.frac (348301652641) (2547324908193) := rfl
  have hInt2 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (348301652641 : Int) * (348301652641 : Int) * (6488864187900475878525249 : Int) = (121314041232451822274881 : Int) * 2547324908193 * 2547324908193 := rfl
  have hBridge6 : (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogY) = N3.frac (121314041232451822274881) (6488864187900475878525249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P04LogY ^ 2) = (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogY) := pow_two q11EdgeS003G030082P04LogY
  have hBridge8 : (q11EdgeS003G030082P04LogY ^ 2) = N3.frac (121314041232451822274881) (6488864187900475878525249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P04LogH2 = N3.frac (7107571470311888527754514427533053720315613800714005929274738850618034013216) (35062713911679440918178899063384223244336660384145492823373532664272588366955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P04LogH3 = N3.frac (156665604427296784111132865150280188821185982664765) (1080704200191444093102030989450037588157853683141359) := rfl
  have hInt19 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1080704200191444093102030989450037588157853683141359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7012542782335888183635779812676844648867332076829098564674706532854517673391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121314041232451822274881 : Int) * (156665604427296784111132865150280188821185982664765 : Int) * (7012542782335888183635779812676844648867332076829098564674706532854517673391 : Int) = (19005737595200068823746922971241814289656344776981472920006463552703267965 : Int) * 6488864187900475878525249 * 1080704200191444093102030989450037588157853683141359 := rfl
  have hBridge23 : ((q11EdgeS003G030082P04LogY ^ 2) * q11EdgeS003G030082P04LogH3) = N3.frac (19005737595200068823746922971241814289656344776981472920006463552703267965) (7012542782335888183635779812676844648867332076829098564674706532854517673391) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7012542782335888183635779812676844648867332076829098564674706532854517673391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35062713911679440918178899063384223244336660384145492823373532664272588366955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7012542782335888183635779812676844648867332076829098564674706532854517673391 + (19005737595200068823746922971241814289656344776981472920006463552703267965 : Int) * 5) * (35062713911679440918178899063384223244336660384145492823373532664272588366955 : Int) = (7107571470311888527754514427533053720315613800714005929274738850618034013216 : Int) * 5 * 7012542782335888183635779812676844648867332076829098564674706532854517673391 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082P04LogY ^ 2) * q11EdgeS003G030082P04LogH3)) = N3.frac (7107571470311888527754514427533053720315613800714005929274738850618034013216) (35062713911679440918178899063384223244336660384145492823373532664272588366955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35062713911679440918178899063384223244336660384145492823373532664272588366955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35062713911679440918178899063384223244336660384145492823373532664272588366955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7107571470311888527754514427533053720315613800714005929274738850618034013216 : Int) * 35062713911679440918178899063384223244336660384145492823373532664272588366955 = (7107571470311888527754514427533053720315613800714005929274738850618034013216 : Int) * 35062713911679440918178899063384223244336660384145492823373532664272588366955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082P04LogY ^ 2) * q11EdgeS003G030082P04LogH3)) = q11EdgeS003G030082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P04LogY ^ 2) 2 3 q11EdgeS003G030082P04LogH3 q11EdgeS003G030082P04LogH2 q11EdgeS003G030082P04LogH3_exact hBridge32
theorem q11EdgeS003G030082P04LogH1_exact : hsum (q11EdgeS003G030082P04LogY ^ 2) 1 5 = q11EdgeS003G030082P04LogH1 := by
  have hBridge1 : q11EdgeS003G030082P04LogY = N3.frac (348301652641) (2547324908193) := rfl
  have hInt2 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (348301652641 : Int) * (348301652641 : Int) * (6488864187900475878525249 : Int) = (121314041232451822274881 : Int) * 2547324908193 * 2547324908193 := rfl
  have hBridge6 : (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogY) = N3.frac (121314041232451822274881) (6488864187900475878525249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P04LogY ^ 2) = (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogY) := pow_two q11EdgeS003G030082P04LogY
  have hBridge8 : (q11EdgeS003G030082P04LogY ^ 2) = N3.frac (121314041232451822274881) (6488864187900475878525249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P04LogH1 = N3.frac (76701311095777525771617217826472977815349918478192245474269953615139321824508589901625401280020409561) (227517188632096533311252469826223714188995940769298913640919849088855109767933776640027902578644746795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P04LogH2 = N3.frac (7107571470311888527754514427533053720315613800714005929274738850618034013216) (35062713911679440918178899063384223244336660384145492823373532664272588366955) := rfl
  have hInt19 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35062713911679440918178899063384223244336660384145492823373532664272588366955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (227517188632096533311252469826223714188995940769298913640919849088855109767933776640027902578644746795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121314041232451822274881 : Int) * (7107571470311888527754514427533053720315613800714005929274738850618034013216 : Int) * (227517188632096533311252469826223714188995940769298913640919849088855109767933776640027902578644746795 : Int) = (862248218412014667866394551065073085684604888425940927296670585520951901863997688282767087138827296 : Int) * 6488864187900475878525249 * 35062713911679440918178899063384223244336660384145492823373532664272588366955 := rfl
  have hBridge23 : ((q11EdgeS003G030082P04LogY ^ 2) * q11EdgeS003G030082P04LogH2) = N3.frac (862248218412014667866394551065073085684604888425940927296670585520951901863997688282767087138827296) (227517188632096533311252469826223714188995940769298913640919849088855109767933776640027902578644746795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (227517188632096533311252469826223714188995940769298913640919849088855109767933776640027902578644746795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (227517188632096533311252469826223714188995940769298913640919849088855109767933776640027902578644746795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 227517188632096533311252469826223714188995940769298913640919849088855109767933776640027902578644746795 + (862248218412014667866394551065073085684604888425940927296670585520951901863997688282767087138827296 : Int) * 3) * (227517188632096533311252469826223714188995940769298913640919849088855109767933776640027902578644746795 : Int) = (76701311095777525771617217826472977815349918478192245474269953615139321824508589901625401280020409561 : Int) * 3 * 227517188632096533311252469826223714188995940769298913640919849088855109767933776640027902578644746795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082P04LogY ^ 2) * q11EdgeS003G030082P04LogH2)) = N3.frac (76701311095777525771617217826472977815349918478192245474269953615139321824508589901625401280020409561) (227517188632096533311252469826223714188995940769298913640919849088855109767933776640027902578644746795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (227517188632096533311252469826223714188995940769298913640919849088855109767933776640027902578644746795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (227517188632096533311252469826223714188995940769298913640919849088855109767933776640027902578644746795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76701311095777525771617217826472977815349918478192245474269953615139321824508589901625401280020409561 : Int) * 227517188632096533311252469826223714188995940769298913640919849088855109767933776640027902578644746795 = (76701311095777525771617217826472977815349918478192245474269953615139321824508589901625401280020409561 : Int) * 227517188632096533311252469826223714188995940769298913640919849088855109767933776640027902578644746795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082P04LogY ^ 2) * q11EdgeS003G030082P04LogH2)) = q11EdgeS003G030082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P04LogY ^ 2) 1 4 q11EdgeS003G030082P04LogH2 q11EdgeS003G030082P04LogH1 q11EdgeS003G030082P04LogH2_exact hBridge32
theorem q11EdgeS003G030082P04LogH0_exact : hsum (q11EdgeS003G030082P04LogY ^ 2) 0 6 = q11EdgeS003G030082P04LogH0 := by
  have hBridge1 : q11EdgeS003G030082P04LogY = N3.frac (348301652641) (2547324908193) := rfl
  have hInt2 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (348301652641 : Int) * (348301652641 : Int) * (6488864187900475878525249 : Int) = (121314041232451822274881 : Int) * 2547324908193 * 2547324908193 := rfl
  have hBridge6 : (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogY) = N3.frac (121314041232451822274881) (6488864187900475878525249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P04LogY ^ 2) = (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogY) := pow_two q11EdgeS003G030082P04LogY
  have hBridge8 : (q11EdgeS003G030082P04LogY ^ 2) = N3.frac (121314041232451822274881) (6488864187900475878525249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P04LogH0 = N3.frac (1485633083463464723266743159463997033470784750948700765585313055354407842906431230166085316836827531675250653216739845961864196) (1476328137446608454043320596196707559522738864528788307179296950088503465531993179024272849039575312239160138886845885619326955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P04LogH1 = N3.frac (76701311095777525771617217826472977815349918478192245474269953615139321824508589901625401280020409561) (227517188632096533311252469826223714188995940769298913640919849088855109767933776640027902578644746795) := rfl
  have hInt19 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (227517188632096533311252469826223714188995940769298913640919849088855109767933776640027902578644746795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1476328137446608454043320596196707559522738864528788307179296950088503465531993179024272849039575312239160138886845885619326955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121314041232451822274881 : Int) * (76701311095777525771617217826472977815349918478192245474269953615139321824508589901625401280020409561 : Int) * (1476328137446608454043320596196707559522738864528788307179296950088503465531993179024272849039575312239160138886845885619326955 : Int) = (9304946016856269223422563267289473948045886419912458406016105265904377374438051141812467797252219436090514329893960342537241 : Int) * 6488864187900475878525249 * 227517188632096533311252469826223714188995940769298913640919849088855109767933776640027902578644746795 := rfl
  have hBridge23 : ((q11EdgeS003G030082P04LogY ^ 2) * q11EdgeS003G030082P04LogH1) = N3.frac (9304946016856269223422563267289473948045886419912458406016105265904377374438051141812467797252219436090514329893960342537241) (1476328137446608454043320596196707559522738864528788307179296950088503465531993179024272849039575312239160138886845885619326955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1476328137446608454043320596196707559522738864528788307179296950088503465531993179024272849039575312239160138886845885619326955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1476328137446608454043320596196707559522738864528788307179296950088503465531993179024272849039575312239160138886845885619326955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1476328137446608454043320596196707559522738864528788307179296950088503465531993179024272849039575312239160138886845885619326955 + (9304946016856269223422563267289473948045886419912458406016105265904377374438051141812467797252219436090514329893960342537241 : Int) * 1) * (1476328137446608454043320596196707559522738864528788307179296950088503465531993179024272849039575312239160138886845885619326955 : Int) = (1485633083463464723266743159463997033470784750948700765585313055354407842906431230166085316836827531675250653216739845961864196 : Int) * 1 * 1476328137446608454043320596196707559522738864528788307179296950088503465531993179024272849039575312239160138886845885619326955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082P04LogY ^ 2) * q11EdgeS003G030082P04LogH1)) = N3.frac (1485633083463464723266743159463997033470784750948700765585313055354407842906431230166085316836827531675250653216739845961864196) (1476328137446608454043320596196707559522738864528788307179296950088503465531993179024272849039575312239160138886845885619326955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1476328137446608454043320596196707559522738864528788307179296950088503465531993179024272849039575312239160138886845885619326955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1476328137446608454043320596196707559522738864528788307179296950088503465531993179024272849039575312239160138886845885619326955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1485633083463464723266743159463997033470784750948700765585313055354407842906431230166085316836827531675250653216739845961864196 : Int) * 1476328137446608454043320596196707559522738864528788307179296950088503465531993179024272849039575312239160138886845885619326955 = (1485633083463464723266743159463997033470784750948700765585313055354407842906431230166085316836827531675250653216739845961864196 : Int) * 1476328137446608454043320596196707559522738864528788307179296950088503465531993179024272849039575312239160138886845885619326955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082P04LogY ^ 2) * q11EdgeS003G030082P04LogH1)) = q11EdgeS003G030082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P04LogY ^ 2) 0 5 q11EdgeS003G030082P04LogH1 q11EdgeS003G030082P04LogH0 q11EdgeS003G030082P04LogH1_exact hBridge32
theorem q11EdgeS003G030082P04LogP0_exact : (q11EdgeS003G030082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G030082P04LogP0 := by
  have hBridge1 : q11EdgeS003G030082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G030082P04LogP1_exact : (q11EdgeS003G030082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G030082P04LogP1 := by
  have hBridge1 : q11EdgeS003G030082P04LogP1 = N3.frac (121314041232451822274881) (6488864187900475878525249) := rfl
  have hBridge2 : q11EdgeS003G030082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082P04LogY = N3.frac (348301652641) (2547324908193) := rfl
  have hInt4 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (348301652641 : Int) * (348301652641 : Int) * (6488864187900475878525249 : Int) = (121314041232451822274881 : Int) * 2547324908193 * 2547324908193 := rfl
  have hBridge8 : (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogY) = N3.frac (121314041232451822274881) (6488864187900475878525249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P04LogY ^ 2) = (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogY) := pow_two q11EdgeS003G030082P04LogY
  have hBridge10 : (q11EdgeS003G030082P04LogY ^ 2) = N3.frac (121314041232451822274881) (6488864187900475878525249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (121314041232451822274881 : Int) * (6488864187900475878525249 : Int) = (121314041232451822274881 : Int) * 1 * 6488864187900475878525249 := rfl
  have hBridge15 : (q11EdgeS003G030082P04LogP0 * (q11EdgeS003G030082P04LogY ^ 2)) = N3.frac (121314041232451822274881) (6488864187900475878525249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121314041232451822274881 : Int) * 6488864187900475878525249 = (121314041232451822274881 : Int) * 6488864187900475878525249 := rfl
  have hBridge19 : (q11EdgeS003G030082P04LogP0 * (q11EdgeS003G030082P04LogY ^ 2)) = q11EdgeS003G030082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P04LogY ^ 2) 0 q11EdgeS003G030082P04LogP0 q11EdgeS003G030082P04LogP1 q11EdgeS003G030082P04LogP0_exact hBridge19
theorem q11EdgeS003G030082P04LogP2_exact : (q11EdgeS003G030082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G030082P04LogP2 := by
  have hBridge1 : q11EdgeS003G030082P04LogP2 = N3.frac (14717096600149020849993103487154862641923564161) (42105358449017302328650558030520944993163130512001) := rfl
  have hBridge2 : q11EdgeS003G030082P04LogP1 = N3.frac (121314041232451822274881) (6488864187900475878525249) := rfl
  have hBridge3 : q11EdgeS003G030082P04LogY = N3.frac (348301652641) (2547324908193) := rfl
  have hInt4 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (348301652641 : Int) * (348301652641 : Int) * (6488864187900475878525249 : Int) = (121314041232451822274881 : Int) * 2547324908193 * 2547324908193 := rfl
  have hBridge8 : (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogY) = N3.frac (121314041232451822274881) (6488864187900475878525249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P04LogY ^ 2) = (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogY) := pow_two q11EdgeS003G030082P04LogY
  have hBridge10 : (q11EdgeS003G030082P04LogY ^ 2) = N3.frac (121314041232451822274881) (6488864187900475878525249) := hBridge9.trans hBridge8
  have hInt11 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42105358449017302328650558030520944993163130512001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121314041232451822274881 : Int) * (121314041232451822274881 : Int) * (42105358449017302328650558030520944993163130512001 : Int) = (14717096600149020849993103487154862641923564161 : Int) * 6488864187900475878525249 * 6488864187900475878525249 := rfl
  have hBridge15 : (q11EdgeS003G030082P04LogP1 * (q11EdgeS003G030082P04LogY ^ 2)) = N3.frac (14717096600149020849993103487154862641923564161) (42105358449017302328650558030520944993163130512001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42105358449017302328650558030520944993163130512001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42105358449017302328650558030520944993163130512001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14717096600149020849993103487154862641923564161 : Int) * 42105358449017302328650558030520944993163130512001 = (14717096600149020849993103487154862641923564161 : Int) * 42105358449017302328650558030520944993163130512001 := rfl
  have hBridge19 : (q11EdgeS003G030082P04LogP1 * (q11EdgeS003G030082P04LogY ^ 2)) = q11EdgeS003G030082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P04LogY ^ 2) 1 q11EdgeS003G030082P04LogP1 q11EdgeS003G030082P04LogP2 q11EdgeS003G030082P04LogP1_exact hBridge19
theorem q11EdgeS003G030082P04LogP3_exact : (q11EdgeS003G030082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G030082P04LogP3 := by
  have hBridge1 : q11EdgeS003G030082P04LogP3 = N3.frac (1785390463772454844806013804800396573182339278421166472832942582139841) (273215952558541098063731681013383557748077873123211632389923631150176013249) := rfl
  have hBridge2 : q11EdgeS003G030082P04LogP2 = N3.frac (14717096600149020849993103487154862641923564161) (42105358449017302328650558030520944993163130512001) := rfl
  have hBridge3 : q11EdgeS003G030082P04LogY = N3.frac (348301652641) (2547324908193) := rfl
  have hInt4 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (348301652641 : Int) * (348301652641 : Int) * (6488864187900475878525249 : Int) = (121314041232451822274881 : Int) * 2547324908193 * 2547324908193 := rfl
  have hBridge8 : (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogY) = N3.frac (121314041232451822274881) (6488864187900475878525249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P04LogY ^ 2) = (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogY) := pow_two q11EdgeS003G030082P04LogY
  have hBridge10 : (q11EdgeS003G030082P04LogY ^ 2) = N3.frac (121314041232451822274881) (6488864187900475878525249) := hBridge9.trans hBridge8
  have hInt11 : (42105358449017302328650558030520944993163130512001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (273215952558541098063731681013383557748077873123211632389923631150176013249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14717096600149020849993103487154862641923564161 : Int) * (121314041232451822274881 : Int) * (273215952558541098063731681013383557748077873123211632389923631150176013249 : Int) = (1785390463772454844806013804800396573182339278421166472832942582139841 : Int) * 42105358449017302328650558030520944993163130512001 * 6488864187900475878525249 := rfl
  have hBridge15 : (q11EdgeS003G030082P04LogP2 * (q11EdgeS003G030082P04LogY ^ 2)) = N3.frac (1785390463772454844806013804800396573182339278421166472832942582139841) (273215952558541098063731681013383557748077873123211632389923631150176013249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (273215952558541098063731681013383557748077873123211632389923631150176013249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (273215952558541098063731681013383557748077873123211632389923631150176013249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1785390463772454844806013804800396573182339278421166472832942582139841 : Int) * 273215952558541098063731681013383557748077873123211632389923631150176013249 = (1785390463772454844806013804800396573182339278421166472832942582139841 : Int) * 273215952558541098063731681013383557748077873123211632389923631150176013249 := rfl
  have hBridge19 : (q11EdgeS003G030082P04LogP2 * (q11EdgeS003G030082P04LogY ^ 2)) = q11EdgeS003G030082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P04LogY ^ 2) 2 q11EdgeS003G030082P04LogP2 q11EdgeS003G030082P04LogP3 q11EdgeS003G030082P04LogP2_exact hBridge19
theorem q11EdgeS003G030082P04LogP4_exact : (q11EdgeS003G030082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G030082P04LogP4 := by
  have hBridge1 : q11EdgeS003G030082P04LogP4 = N3.frac (216592932338117868489547433922242612373428218134424718677181015727378204866063789161483633921) (1772861210120232727100668596048496474199968369630900625773401421471598257931951506285931708405024001) := rfl
  have hBridge2 : q11EdgeS003G030082P04LogP3 = N3.frac (1785390463772454844806013804800396573182339278421166472832942582139841) (273215952558541098063731681013383557748077873123211632389923631150176013249) := rfl
  have hBridge3 : q11EdgeS003G030082P04LogY = N3.frac (348301652641) (2547324908193) := rfl
  have hInt4 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (348301652641 : Int) * (348301652641 : Int) * (6488864187900475878525249 : Int) = (121314041232451822274881 : Int) * 2547324908193 * 2547324908193 := rfl
  have hBridge8 : (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogY) = N3.frac (121314041232451822274881) (6488864187900475878525249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P04LogY ^ 2) = (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogY) := pow_two q11EdgeS003G030082P04LogY
  have hBridge10 : (q11EdgeS003G030082P04LogY ^ 2) = N3.frac (121314041232451822274881) (6488864187900475878525249) := hBridge9.trans hBridge8
  have hInt11 : (273215952558541098063731681013383557748077873123211632389923631150176013249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1772861210120232727100668596048496474199968369630900625773401421471598257931951506285931708405024001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1785390463772454844806013804800396573182339278421166472832942582139841 : Int) * (121314041232451822274881 : Int) * (1772861210120232727100668596048496474199968369630900625773401421471598257931951506285931708405024001 : Int) = (216592932338117868489547433922242612373428218134424718677181015727378204866063789161483633921 : Int) * 273215952558541098063731681013383557748077873123211632389923631150176013249 * 6488864187900475878525249 := rfl
  have hBridge15 : (q11EdgeS003G030082P04LogP3 * (q11EdgeS003G030082P04LogY ^ 2)) = N3.frac (216592932338117868489547433922242612373428218134424718677181015727378204866063789161483633921) (1772861210120232727100668596048496474199968369630900625773401421471598257931951506285931708405024001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1772861210120232727100668596048496474199968369630900625773401421471598257931951506285931708405024001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1772861210120232727100668596048496474199968369630900625773401421471598257931951506285931708405024001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (216592932338117868489547433922242612373428218134424718677181015727378204866063789161483633921 : Int) * 1772861210120232727100668596048496474199968369630900625773401421471598257931951506285931708405024001 = (216592932338117868489547433922242612373428218134424718677181015727378204866063789161483633921 : Int) * 1772861210120232727100668596048496474199968369630900625773401421471598257931951506285931708405024001 := rfl
  have hBridge19 : (q11EdgeS003G030082P04LogP3 * (q11EdgeS003G030082P04LogY ^ 2)) = q11EdgeS003G030082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P04LogY ^ 2) 3 q11EdgeS003G030082P04LogP3 q11EdgeS003G030082P04LogP4 q11EdgeS003G030082P04LogP3_exact hBridge19
theorem q11EdgeS003G030082P04LogP5_exact : (q11EdgeS003G030082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G030082P04LogP5 := by
  have hBridge1 : q11EdgeS003G030082P04LogP5 = N3.frac (26275763924324078774629065885473597868342367921539649056397792313729762391969975815314823276920388117615236837838401) (11503855616467078862675225424909409554722640502821727068929586624066260770379167628760567654853833601863585497819578329501249) := rfl
  have hBridge2 : q11EdgeS003G030082P04LogP4 = N3.frac (216592932338117868489547433922242612373428218134424718677181015727378204866063789161483633921) (1772861210120232727100668596048496474199968369630900625773401421471598257931951506285931708405024001) := rfl
  have hBridge3 : q11EdgeS003G030082P04LogY = N3.frac (348301652641) (2547324908193) := rfl
  have hInt4 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (348301652641 : Int) * (348301652641 : Int) * (6488864187900475878525249 : Int) = (121314041232451822274881 : Int) * 2547324908193 * 2547324908193 := rfl
  have hBridge8 : (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogY) = N3.frac (121314041232451822274881) (6488864187900475878525249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P04LogY ^ 2) = (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogY) := pow_two q11EdgeS003G030082P04LogY
  have hBridge10 : (q11EdgeS003G030082P04LogY ^ 2) = N3.frac (121314041232451822274881) (6488864187900475878525249) := hBridge9.trans hBridge8
  have hInt11 : (1772861210120232727100668596048496474199968369630900625773401421471598257931951506285931708405024001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11503855616467078862675225424909409554722640502821727068929586624066260770379167628760567654853833601863585497819578329501249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (216592932338117868489547433922242612373428218134424718677181015727378204866063789161483633921 : Int) * (121314041232451822274881 : Int) * (11503855616467078862675225424909409554722640502821727068929586624066260770379167628760567654853833601863585497819578329501249 : Int) = (26275763924324078774629065885473597868342367921539649056397792313729762391969975815314823276920388117615236837838401 : Int) * 1772861210120232727100668596048496474199968369630900625773401421471598257931951506285931708405024001 * 6488864187900475878525249 := rfl
  have hBridge15 : (q11EdgeS003G030082P04LogP4 * (q11EdgeS003G030082P04LogY ^ 2)) = N3.frac (26275763924324078774629065885473597868342367921539649056397792313729762391969975815314823276920388117615236837838401) (11503855616467078862675225424909409554722640502821727068929586624066260770379167628760567654853833601863585497819578329501249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11503855616467078862675225424909409554722640502821727068929586624066260770379167628760567654853833601863585497819578329501249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11503855616467078862675225424909409554722640502821727068929586624066260770379167628760567654853833601863585497819578329501249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26275763924324078774629065885473597868342367921539649056397792313729762391969975815314823276920388117615236837838401 : Int) * 11503855616467078862675225424909409554722640502821727068929586624066260770379167628760567654853833601863585497819578329501249 = (26275763924324078774629065885473597868342367921539649056397792313729762391969975815314823276920388117615236837838401 : Int) * 11503855616467078862675225424909409554722640502821727068929586624066260770379167628760567654853833601863585497819578329501249 := rfl
  have hBridge19 : (q11EdgeS003G030082P04LogP4 * (q11EdgeS003G030082P04LogY ^ 2)) = q11EdgeS003G030082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P04LogY ^ 2) 4 q11EdgeS003G030082P04LogP4 q11EdgeS003G030082P04LogP5 q11EdgeS003G030082P04LogP4_exact hBridge19
theorem q11EdgeS003G030082P04LogP6_exact : (q11EdgeS003G030082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G030082P04LogP6 := by
  have hBridge1 : q11EdgeS003G030082P04LogP6 = N3.frac (3187619108129621395626290751538226193102792041127113367557515994098285110115464149458960762557039414253996368040203434363689771238479505281) (74646956732470979989183774027502957127839881795294278435530943430955137184627729779222475420169855207411602570662364242664338508861209193363823536001) := rfl
  have hBridge2 : q11EdgeS003G030082P04LogP5 = N3.frac (26275763924324078774629065885473597868342367921539649056397792313729762391969975815314823276920388117615236837838401) (11503855616467078862675225424909409554722640502821727068929586624066260770379167628760567654853833601863585497819578329501249) := rfl
  have hBridge3 : q11EdgeS003G030082P04LogY = N3.frac (348301652641) (2547324908193) := rfl
  have hInt4 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (348301652641 : Int) * (348301652641 : Int) * (6488864187900475878525249 : Int) = (121314041232451822274881 : Int) * 2547324908193 * 2547324908193 := rfl
  have hBridge8 : (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogY) = N3.frac (121314041232451822274881) (6488864187900475878525249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P04LogY ^ 2) = (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogY) := pow_two q11EdgeS003G030082P04LogY
  have hBridge10 : (q11EdgeS003G030082P04LogY ^ 2) = N3.frac (121314041232451822274881) (6488864187900475878525249) := hBridge9.trans hBridge8
  have hInt11 : (11503855616467078862675225424909409554722640502821727068929586624066260770379167628760567654853833601863585497819578329501249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (74646956732470979989183774027502957127839881795294278435530943430955137184627729779222475420169855207411602570662364242664338508861209193363823536001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26275763924324078774629065885473597868342367921539649056397792313729762391969975815314823276920388117615236837838401 : Int) * (121314041232451822274881 : Int) * (74646956732470979989183774027502957127839881795294278435530943430955137184627729779222475420169855207411602570662364242664338508861209193363823536001 : Int) = (3187619108129621395626290751538226193102792041127113367557515994098285110115464149458960762557039414253996368040203434363689771238479505281 : Int) * 11503855616467078862675225424909409554722640502821727068929586624066260770379167628760567654853833601863585497819578329501249 * 6488864187900475878525249 := rfl
  have hBridge15 : (q11EdgeS003G030082P04LogP5 * (q11EdgeS003G030082P04LogY ^ 2)) = N3.frac (3187619108129621395626290751538226193102792041127113367557515994098285110115464149458960762557039414253996368040203434363689771238479505281) (74646956732470979989183774027502957127839881795294278435530943430955137184627729779222475420169855207411602570662364242664338508861209193363823536001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (74646956732470979989183774027502957127839881795294278435530943430955137184627729779222475420169855207411602570662364242664338508861209193363823536001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (74646956732470979989183774027502957127839881795294278435530943430955137184627729779222475420169855207411602570662364242664338508861209193363823536001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3187619108129621395626290751538226193102792041127113367557515994098285110115464149458960762557039414253996368040203434363689771238479505281 : Int) * 74646956732470979989183774027502957127839881795294278435530943430955137184627729779222475420169855207411602570662364242664338508861209193363823536001 = (3187619108129621395626290751538226193102792041127113367557515994098285110115464149458960762557039414253996368040203434363689771238479505281 : Int) * 74646956732470979989183774027502957127839881795294278435530943430955137184627729779222475420169855207411602570662364242664338508861209193363823536001 := rfl
  have hBridge19 : (q11EdgeS003G030082P04LogP5 * (q11EdgeS003G030082P04LogY ^ 2)) = q11EdgeS003G030082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P04LogY ^ 2) 5 q11EdgeS003G030082P04LogP5 q11EdgeS003G030082P04LogP6 q11EdgeS003G030082P04LogP5_exact hBridge19
def q11EdgeS003G030082P04LogPositive : QI := ⟨((532348021297 : Rat) / 549755813888), ((532348021311 : Rat) / 549755813888)⟩
theorem q11EdgeS003G030082P04LogPositive_exact : logPos q11EdgeS003G030082P04LogArgument q11EdgeS003G030082P04LogK = q11EdgeS003G030082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G030082P04LogArgument q11EdgeS003G030082P04LogK q11EdgeS003G030082P04LogDown q11EdgeS003G030082P04LogUp q11EdgeS003G030082P04LogY q11EdgeS003G030082P04LogH0 q11EdgeS003G030082P04LogP6 q11EdgeS003G030082P04LogPositive
    q11EdgeS003G030082P04LogDown_exact q11EdgeS003G030082P04LogUp_exact q11EdgeS003G030082P04LogY_exact q11EdgeS003G030082P04LogH0_exact q11EdgeS003G030082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P04LogDown = N3.frac (1447813280417) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G030082P04LogUp = N3.frac (723906640209) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G030082P04LogY = N3.frac (348301652641) (2547324908193) := rfl
  have hBridge7 : q11EdgeS003G030082P04LogH0 = N3.frac (1485633083463464723266743159463997033470784750948700765585313055354407842906431230166085316836827531675250653216739845961864196) (1476328137446608454043320596196707559522738864528788307179296950088503465531993179024272849039575312239160138886845885619326955) := rfl
  have hBridge8 : q11EdgeS003G030082P04LogP6 = N3.frac (3187619108129621395626290751538226193102792041127113367557515994098285110115464149458960762557039414253996368040203434363689771238479505281) (74646956732470979989183774027502957127839881795294278435530943430955137184627729779222475420169855207411602570662364242664338508861209193363823536001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1447813280417 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1447813280416 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G030082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2547324908193 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2547324908192 rfl
  have hInt15 : (0 : Int) * 2547324908193 ≤ (348301652641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 348301652641 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G030082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1476328137446608454043320596196707559522738864528788307179296950088503465531993179024272849039575312239160138886845885619326955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3760687437183924565635119297351644109030129860981708738791034486174481993561046864662308048498318730473327910049359824800591814591825242315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (348301652641 : Int) * (1485633083463464723266743159463997033470784750948700765585313055354407842906431230166085316836827531675250653216739845961864196 : Int) * (3760687437183924565635119297351644109030129860981708738791034486174481993561046864662308048498318730473327910049359824800591814591825242315 : Int) = (517448458188469451257610366714991966497395720946614069265146474857293365648241906194262168763671131813978577833305271114673069728006741636 : Int) * 2547324908193 * 1476328137446608454043320596196707559522738864528788307179296950088503465531993179024272849039575312239160138886845885619326955 := rfl
  have hBridge21 : (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogH0) = N3.frac (517448458188469451257610366714991966497395720946614069265146474857293365648241906194262168763671131813978577833305271114673069728006741636) (3760687437183924565635119297351644109030129860981708738791034486174481993561046864662308048498318730473327910049359824800591814591825242315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3760687437183924565635119297351644109030129860981708738791034486174481993561046864662308048498318730473327910049359824800591814591825242315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3760687437183924565635119297351644109030129860981708738791034486174481993561046864662308048498318730473327910049359824800591814591825242315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (517448458188469451257610366714991966497395720946614069265146474857293365648241906194262168763671131813978577833305271114673069728006741636 : Int) * (3760687437183924565635119297351644109030129860981708738791034486174481993561046864662308048498318730473327910049359824800591814591825242315 : Int) = (1034896916376938902515220733429983932994791441893228138530292949714586731296483812388524337527342263627957155666610542229346139456013483272 : Int) * 1 * 3760687437183924565635119297351644109030129860981708738791034486174481993561046864662308048498318730473327910049359824800591814591825242315 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogH0)) = N3.frac (1034896916376938902515220733429983932994791441893228138530292949714586731296483812388524337527342263627957155666610542229346139456013483272) (3760687437183924565635119297351644109030129860981708738791034486174481993561046864662308048498318730473327910049359824800591814591825242315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (74646956732470979989183774027502957127839881795294278435530943430955137184627729779222475420169855207411602570662364242664338508861209193363823536001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (190150052205428482362984297307614228122710741858601969835207040144468471263133552250739904358606375516685863491475509789645262065799954225464469373691199955356193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (348301652641 : Int) * (3187619108129621395626290751538226193102792041127113367557515994098285110115464149458960762557039414253996368040203434363689771238479505281 : Int) * (190150052205428482362984297307614228122710741858601969835207040144468471263133552250739904358606375516685863491475509789645262065799954225464469373691199955356193 : Int) = (1110253003351577610542269957989538095943376463515915226274045694365222706437218829587343459604990421012841547127214530518717117564989641021380387097121 : Int) * 2547324908193 * 74646956732470979989183774027502957127839881795294278435530943430955137184627729779222475420169855207411602570662364242664338508861209193363823536001 := rfl
  have hBridge31 : (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogP6) = N3.frac (1110253003351577610542269957989538095943376463515915226274045694365222706437218829587343459604990421012841547127214530518717117564989641021380387097121) (190150052205428482362984297307614228122710741858601969835207040144468471263133552250739904358606375516685863491475509789645262065799954225464469373691199955356193) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2547324908193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (348301652641 : Int) * (348301652641 : Int) * (6488864187900475878525249 : Int) = (121314041232451822274881 : Int) * 2547324908193 * 2547324908193 := rfl
  have hBridge36 : (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogY) = N3.frac (121314041232451822274881) (6488864187900475878525249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G030082P04LogY ^ 2) = (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogY) := pow_two q11EdgeS003G030082P04LogY
  have hBridge38 : (q11EdgeS003G030082P04LogY ^ 2) = N3.frac (121314041232451822274881) (6488864187900475878525249) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6488864187900475878525249 - (121314041232451822274881 : Int) * 1) * (6488864187900475878525249 : Int) = (6367550146668024056250368 : Int) * 1 * 6488864187900475878525249 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G030082P04LogY ^ 2)) = N3.frac (6367550146668024056250368) (6488864187900475878525249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (190150052205428482362984297307614228122710741858601969835207040144468471263133552250739904358606375516685863491475509789645262065799954225464469373691199955356193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6488864187900475878525249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (186595058510751384723430883868976786710424614692845630061670391733481488158268588028042630956993258082631465805755842029734016902134238503187552848624742066814976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6367550146668024056250368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1110253003351577610542269957989538095943376463515915226274045694365222706437218829587343459604990421012841547127214530518717117564989641021380387097121 : Int) * 6488864187900475878525249 * (186595058510751384723430883868976786710424614692845630061670391733481488158268588028042630956993258082631465805755842029734016902134238503187552848624742066814976 : Int) = (1110253003351577610542269957989538095943376463515915226274045694365222706437218829587343459604990421012841547127214530518717117564989641021380387097121 : Int) * 190150052205428482362984297307614228122710741858601969835207040144468471263133552250739904358606375516685863491475509789645262065799954225464469373691199955356193 * (6367550146668024056250368 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogP6) / ((1 : Rat) - (q11EdgeS003G030082P04LogY ^ 2))) = N3.frac (1110253003351577610542269957989538095943376463515915226274045694365222706437218829587343459604990421012841547127214530518717117564989641021380387097121) (186595058510751384723430883868976786710424614692845630061670391733481488158268588028042630956993258082631465805755842029734016902134238503187552848624742066814976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (186595058510751384723430883868976786710424614692845630061670391733481488158268588028042630956993258082631465805755842029734016902134238503187552848624742066814976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (93297529255375692361715441934488393355212307346422815030835195866740744079134294014021315478496629041315732902877921014867008451067119251593776424312371033407488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1110253003351577610542269957989538095943376463515915226274045694365222706437218829587343459604990421012841547127214530518717117564989641021380387097121 : Int) * (93297529255375692361715441934488393355212307346422815030835195866740744079134294014021315478496629041315732902877921014867008451067119251593776424312371033407488 : Int) = (1110253003351577610542269957989538095943376463515915226274045694365222706437218829587343459604990421012841547127214530518717117564989641021380387097121 : Int) * 1 * 186595058510751384723430883868976786710424614692845630061670391733481488158268588028042630956993258082631465805755842029734016902134238503187552848624742066814976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogP6) / ((1 : Rat) - (q11EdgeS003G030082P04LogY ^ 2)))) = N3.frac (1110253003351577610542269957989538095943376463515915226274045694365222706437218829587343459604990421012841547127214530518717117564989641021380387097121) (93297529255375692361715441934488393355212307346422815030835195866740744079134294014021315478496629041315732902877921014867008451067119251593776424312371033407488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G030082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G030082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G030082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G030082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((723906640209 : Int) * 1099511627776 - (1447813280417 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G030082P04LogUp - q11EdgeS003G030082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1447813280417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1447813280417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1447813280417 : Int) = (1 : Int) * 1099511627776 * (1447813280417 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G030082P04LogUp - q11EdgeS003G030082P04LogDown) / q11EdgeS003G030082P04LogDown) = N3.frac (1) (1447813280417) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3760687437183924565635119297351644109030129860981708738791034486174481993561046864662308048498318730473327910049359824800591814591825242315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (93297529255375692361715441934488393355212307346422815030835195866740744079134294014021315478496629041315732902877921014867008451067119251593776424312371033407488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5131364109045663079894349306396861634536676904053254826695935772670740924352386170771172351317314597272365309658285655817685464808691558837657703337180406837411840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1034896916376938902515220733429983932994791441893228138530292949714586731296483812388524337527342263627957155666610542229346139456013483272 : Int) * 93297529255375692361715441934488393355212307346422815030835195866740744079134294014021315478496629041315732902877921014867008451067119251593776424312371033407488 - (1110253003351577610542269957989538095943376463515915226274045694365222706437218829587343459604990421012841547127214530518717117564989641021380387097121 : Int) * 3760687437183924565635119297351644109030129860981708738791034486174481993561046864662308048498318730473327910049359824800591814591825242315) * (5131364109045663079894349306396861634536676904053254826695935772670740924352386170771172351317314597272365309658285655817685464808691558837657703337180406837411840 : Int) = (1412091002437992471020590553575072809855881527563439945892378438512673340435773377867335605753727105015865668437226327939485153204331998790529181024118244783624937 : Int) * 3760687437183924565635119297351644109030129860981708738791034486174481993561046864662308048498318730473327910049359824800591814591825242315 * 93297529255375692361715441934488393355212307346422815030835195866740744079134294014021315478496629041315732902877921014867008451067119251593776424312371033407488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogP6) / ((1 : Rat) - (q11EdgeS003G030082P04LogY ^ 2))))) = N3.frac (1412091002437992471020590553575072809855881527563439945892378438512673340435773377867335605753727105015865668437226327939485153204331998790529181024118244783624937) (5131364109045663079894349306396861634536676904053254826695935772670740924352386170771172351317314597272365309658285655817685464808691558837657703337180406837411840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G030082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5131364109045663079894349306396861634536676904053254826695935772670740924352386170771172351317314597272365309658285655817685464808691558837657703337180406837411840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (489365015892568881978449755325018084958713236241651041669457986132692425189245812489621386653644046523319750753239217359322115403050571330800791105001488384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1412091002437992471020590553575072809855881527563439945892378438512673340435773377867335605753727105015865668437226327939485153204331998790529181024118244783624937 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 5131364109045663079894349306396861634536676904053254826695935772670740924352386170771172351317314597272365309658285655817685464808691558837657703337180406837411840) * (489365015892568881978449755325018084958713236241651041669457986132692425189245812489621386653644046523319750753239217359322115403050571330800791105001488384000000000000000000000 : Int) = (473869473175953825936349469670523455307525611450906755572615855424949927202768342757941590413859263138794949004735863823321362242514843561338611175711606645670008543160983577753 : Int) * 5131364109045663079894349306396861634536676904053254826695935772670740924352386170771172351317314597272365309658285655817685464808691558837657703337180406837411840 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogP6) / ((1 : Rat) - (q11EdgeS003G030082P04LogY ^ 2))))) + ((q11EdgeS003G030082P04LogK : Rat) * L2.lo)) = N3.frac (473869473175953825936349469670523455307525611450906755572615855424949927202768342757941590413859263138794949004735863823321362242514843561338611175711606645670008543160983577753) (489365015892568881978449755325018084958713236241651041669457986132692425189245812489621386653644046523319750753239217359322115403050571330800791105001488384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3760687437183924565635119297351644109030129860981708738791034486174481993561046864662308048498318730473327910049359824800591814591825242315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (93297529255375692361715441934488393355212307346422815030835195866740744079134294014021315478496629041315732902877921014867008451067119251593776424312371033407488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (733052015577951868556335615199551662076668129150464975242276538952962989193198024395881764473902085324623615665469379402526494972670222691093957619597200976773120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1034896916376938902515220733429983932994791441893228138530292949714586731296483812388524337527342263627957155666610542229346139456013483272 : Int) * 93297529255375692361715441934488393355212307346422815030835195866740744079134294014021315478496629041315732902877921014867008451067119251593776424312371033407488 + (1110253003351577610542269957989538095943376463515915226274045694365222706437218829587343459604990421012841547127214530518717117564989641021380387097121 : Int) * 3760687437183924565635119297351644109030129860981708738791034486174481993561046864662308048498318730473327910049359824800591814591825242315) * (733052015577951868556335615199551662076668129150464975242276538952962989193198024395881764473902085324623615665469379402526494972670222691093957619597200976773120 : Int) = (201727286080017185912752012962103215033532959731030193839875587628974052402278267939347096715476412224630659249805556874782678794484411674668291648067155337758321 : Int) * 3760687437183924565635119297351644109030129860981708738791034486174481993561046864662308048498318730473327910049359824800591814591825242315 * 93297529255375692361715441934488393355212307346422815030835195866740744079134294014021315478496629041315732902877921014867008451067119251593776424312371033407488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogP6) / ((1 : Rat) - (q11EdgeS003G030082P04LogY ^ 2))))) = N3.frac (201727286080017185912752012962103215033532959731030193839875587628974052402278267939347096715476412224630659249805556874782678794484411674668291648067155337758321) (733052015577951868556335615199551662076668129150464975242276538952962989193198024395881764473902085324623615665469379402526494972670222691093957619597200976773120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (733052015577951868556335615199551662076668129150464975242276538952962989193198024395881764473902085324623615665469379402526494972670222691093957619597200976773120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1447813280417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5131364109045663079894349306396861634536676904053254826695935772670740924352386170771172351317314597272365309658285655817685464808691558837657703337180406837411840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((201727286080017185912752012962103215033532959731030193839875587628974052402278267939347096715476412224630659249805556874782678794484411674668291648067155337758321 : Int) * 1447813280417 + (1 : Int) * 733052015577951868556335615199551662076668129150464975242276538952962989193198024395881764473902085324623615665469379402526494972670222691093957619597200976773120) * (5131364109045663079894349306396861634536676904053254826695935772670740924352386170771172351317314597272365309658285655817685464808691558837657703337180406837411840 : Int) = (1412091002563664518159791105576432331323219051471659550568337681829746984806412438258767312598899007425235356788417754053761766186653656191823755274642108465343767 : Int) * 733052015577951868556335615199551662076668129150464975242276538952962989193198024395881764473902085324623615665469379402526494972670222691093957619597200976773120 * 1447813280417 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogP6) / ((1 : Rat) - (q11EdgeS003G030082P04LogY ^ 2))))) + ((q11EdgeS003G030082P04LogUp - q11EdgeS003G030082P04LogDown) / q11EdgeS003G030082P04LogDown)) = N3.frac (1412091002563664518159791105576432331323219051471659550568337681829746984806412438258767312598899007425235356788417754053761766186653656191823755274642108465343767) (5131364109045663079894349306396861634536676904053254826695935772670740924352386170771172351317314597272365309658285655817685464808691558837657703337180406837411840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G030082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5131364109045663079894349306396861634536676904053254826695935772670740924352386170771172351317314597272365309658285655817685464808691558837657703337180406837411840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (489365015892568881978449755325018084958713236241651041669457986132692425189245812489621386653644046523319750753239217359322115403050571330800791105001488384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1412091002563664518159791105576432331323219051471659550568337681829746984806412438258767312598899007425235356788417754053761766186653656191823755274642108465343767 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 5131364109045663079894349306396861634536676904053254826695935772670740924352386170771172351317314597272365309658285655817685464808691558837657703337180406837411840) * (489365015892568881978449755325018084958713236241651041669457986132692425189245812489621386653644046523319750753239217359322115403050571330800791105001488384000000000000000000000 : Int) = (473869473187938846301523945923117943885104334711272858393059573402581200395873563186799627196078605235137117879715716567571562351231802852521344684330205129762385986792840534887 : Int) * 5131364109045663079894349306396861634536676904053254826695935772670740924352386170771172351317314597272365309658285655817685464808691558837657703337180406837411840 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogP6) / ((1 : Rat) - (q11EdgeS003G030082P04LogY ^ 2))))) + ((q11EdgeS003G030082P04LogUp - q11EdgeS003G030082P04LogDown) / q11EdgeS003G030082P04LogDown)) + ((q11EdgeS003G030082P04LogK : Rat) * L2.hi)) = N3.frac (473869473187938846301523945923117943885104334711272858393059573402581200395873563186799627196078605235137117879715716567571562351231802852521344684330205129762385986792840534887) (489365015892568881978449755325018084958713236241651041669457986132692425189245812489621386653644046523319750753239217359322115403050571330800791105001488384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (489365015892568881978449755325018084958713236241651041669457986132692425189245812489621386653644046523319750753239217359322115403050571330800791105001488384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1064696042594 : Int) * 489365015892568881978449755325018084958713236241651041669457986132692425189245812489621386653644046523319750753239217359322115403050571330800791105001488384000000000000000000000 ≤ (473869473175953825936349469670523455307525611450906755572615855424949927202768342757941590413859263138794949004735863823321362242514843561338611175711606645670008543160983577753 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280554321684073079017253454143013204223709992652109296206818996818104874040190159551131041405386433031795416233498685888726744815094924866252775192190127338759405988405290467328 rfl
  have hInt114 : (473869473175953825936349469670523455307525611450906755572615855424949927202768342757941590413859263138794949004735863823321362242514843561338611175711606645670008543160983577753 : Int) * 1099511627776 < ((1064696042594 : Int)+1) * 489365015892568881978449755325018084958713236241651041669457986132692425189245812489621386653644046523319750753239217359322115403050571330800791105001488384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208810694208495802961196301182004880735003243589541745462638989314587551149055652938490345248257613491524334519740531470595370587955646464548015912811361045240594011594709532671 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogP6) / ((1 : Rat) - (q11EdgeS003G030082P04LogY ^ 2))))) + ((q11EdgeS003G030082P04LogK : Rat) * L2.lo))) = N3.frac (1064696042594) 1099511627776 := root129_rdn_cert (1064696042594 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (489365015892568881978449755325018084958713236241651041669457986132692425189245812489621386653644046523319750753239217359322115403050571330800791105001488384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1064696042622 : Int)-1) * 489365015892568881978449755325018084958713236241651041669457986132692425189245812489621386653644046523319750753239217359322115403050571330800791105001488384000000000000000000000 < (473869473187938846301523945923117943885104334711272858393059573402581200395873563186799627196078605235137117879715716567571562351231802852521344684330205129762385986792840534887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245368143226211592337532739547345779127420191926988175310289316509883487707542049569023643977975492101542675931357963336145706038183983261086359749325905972208134216399886221311 rfl
  have hInt118 : (473869473187938846301523945923117943885104334711272858393059573402581200395873563186799627196078605235137117879715716567571562351231802852521344684330205129762385986792840534887 : Int) * 1099511627776 ≤ (1064696042622 : Int) * 489365015892568881978449755325018084958713236241651041669457986132692425189245812489621386653644046523319750753239217359322115403050571330800791105001488384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 243996872666357289640917015777672305831293044314662866359168669622808937481703762920597742675668554421777074821881254023176409364866588069714431355675582411791865783600113778688 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogP6) / ((1 : Rat) - (q11EdgeS003G030082P04LogY ^ 2))))) + ((q11EdgeS003G030082P04LogUp - q11EdgeS003G030082P04LogDown) / q11EdgeS003G030082P04LogDown)) + ((q11EdgeS003G030082P04LogK : Rat) * L2.hi))) = N3.frac (1064696042622) 1099511627776 := root129_rup_cert (1064696042622 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G030082P04LogPositive.lo = N3.frac (532348021297) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G030082P04LogPositive.hi = N3.frac (532348021311) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1064696042594 : Int) * 549755813888 = (532348021297 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogP6) / ((1 : Rat) - (q11EdgeS003G030082P04LogY ^ 2))))) + ((q11EdgeS003G030082P04LogK : Rat) * L2.lo))) = q11EdgeS003G030082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1064696042622 : Int) * 549755813888 = (532348021311 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082P04LogY * q11EdgeS003G030082P04LogP6) / ((1 : Rat) - (q11EdgeS003G030082P04LogY ^ 2))))) + ((q11EdgeS003G030082P04LogUp - q11EdgeS003G030082P04LogDown) / q11EdgeS003G030082P04LogDown)) + ((q11EdgeS003G030082P04LogK : Rat) * L2.hi))) = q11EdgeS003G030082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G030082P04LogValue : QI := ⟨((532348021297 : Rat) / 549755813888), ((532348021311 : Rat) / 549755813888)⟩
theorem q11EdgeS003G030082P04LogValue_exact : logI q11EdgeS003G030082P04LogArgument = q11EdgeS003G030082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G030082P04LogArgument q11EdgeS003G030082P04LogK q11EdgeS003G030082P04LogPositive q11EdgeS003G030082P04LogValue q11EdgeS003G030082P04LogK_exact q11EdgeS003G030082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P04LogArgument = N3.frac (263174089532464886007439862604600361) (99931039272867182911115034025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99931039272867182911115034025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99931039272867182911115034024999999 rfl
  have hInt7 : (0 : Int) * 99931039272867182911115034025000000 < (263174089532464886007439862604600361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263174089532464886007439862604600360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G030082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082P04LogPositive.lo = N3.frac (532348021297) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G030082P04LogPositive.hi = N3.frac (532348021311) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G030082P04LogValue.lo = N3.frac (532348021297) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G030082P04LogValue.hi = N3.frac (532348021311) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (532348021297 : Int) * 549755813888 = (532348021297 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G030082P04LogPositive.lo = q11EdgeS003G030082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (532348021311 : Int) * 549755813888 = (532348021311 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G030082P04LogPositive.hi = q11EdgeS003G030082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G030082P04AtanMagnitude : Rat := ((495642338945643731 : Rat) / 132335790234375000)
def q11EdgeS003G030082P04AtanReduced : Rat := ((132335790234375000 : Rat) / 495642338945643731)
def q11EdgeS003G030082P04AtanRatio : Rat := ((33700821991856269 : Rat) / 2114905146016949924)
def q11EdgeS003G030082P04AtanDown : Rat := ((17520618225 : Rat) / 1099511627776)
def q11EdgeS003G030082P04AtanUp : Rat := ((8760309113 : Rat) / 549755813888)
def q11EdgeS003G030082P04AtanIndex : Nat := 1
theorem q11EdgeS003G030082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G030082P04AtanArgument = q11EdgeS003G030082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G030082P04AtanArgument = N3.frac (495642338945643731) (132335790234375000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt5 : (0 : Int) * 132335790234375000 ≤ (495642338945643731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 495642338945643731 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G030082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G030082P04AtanMagnitude = N3.frac (495642338945643731) (132335790234375000) := rfl
  have hInt8 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (495642338945643731 : Int) * 132335790234375000 = (495642338945643731 : Int) * 132335790234375000 := rfl
  have hBridge11 : q11EdgeS003G030082P04AtanArgument = q11EdgeS003G030082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G030082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G030082P04AtanMagnitude = q11EdgeS003G030082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G030082P04AtanMagnitude = N3.frac (495642338945643731) (132335790234375000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt5 : (1 : Int) * 132335790234375000 < (495642338945643731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363306548711268730 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G030082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (495642338945643731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (495642338945643731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 132335790234375000 * (495642338945643731 : Int) = (132335790234375000 : Int) * 1 * (495642338945643731 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G030082P04AtanMagnitude) = N3.frac (132335790234375000) (495642338945643731) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G030082P04AtanReduced = N3.frac (132335790234375000) (495642338945643731) := rfl
  have hInt14 : (495642338945643731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (495642338945643731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (132335790234375000 : Int) * 495642338945643731 = (132335790234375000 : Int) * 495642338945643731 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G030082P04AtanMagnitude) = q11EdgeS003G030082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G030082P04AtanIndex_exact : atIdx q11EdgeS003G030082P04AtanReduced = q11EdgeS003G030082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G030082P04AtanReduced = N3.frac (132335790234375000) (495642338945643731) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (495642338945643731 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495642338945643730 rfl
  have hInt12 : (1 : Int) * 495642338945643731 ≤ (132335790234375000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 563043982929356269 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G030082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (495642338945643731 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495642338945643730 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (132335790234375000 : Int) * 8 < (3 : Int) * 495642338945643731 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428240694961931192 rfl
  have hBridge25 : q11EdgeS003G030082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G030082P04AtanIndex]
theorem q11EdgeS003G030082P04AtanRatio_exact : (q11EdgeS003G030082P04AtanReduced - (q11EdgeS003G030082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G030082P04AtanReduced * ((q11EdgeS003G030082P04AtanIndex : Rat) / 4)) = q11EdgeS003G030082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G030082P04AtanReduced = N3.frac (132335790234375000) (495642338945643731) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G030082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G030082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G030082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G030082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (495642338945643731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1982569355782574924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((132335790234375000 : Int) * 4 - (1 : Int) * 495642338945643731) * (1982569355782574924 : Int) = (33700821991856269 : Int) * 495642338945643731 * 4 := rfl
  have hBridge16 : (q11EdgeS003G030082P04AtanReduced - ((q11EdgeS003G030082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (33700821991856269) (1982569355782574924) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (495642338945643731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (495642338945643731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (132335790234375000 : Int) * (1 : Int) * (495642338945643731 : Int) = (33083947558593750 : Int) * 495642338945643731 * 4 := rfl
  have hBridge22 : (q11EdgeS003G030082P04AtanReduced * ((q11EdgeS003G030082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (33083947558593750) (495642338945643731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (495642338945643731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (495642338945643731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 495642338945643731 + (33083947558593750 : Int) * 1) * (495642338945643731 : Int) = (528726286504237481 : Int) * 1 * 495642338945643731 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G030082P04AtanReduced * ((q11EdgeS003G030082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (528726286504237481) (495642338945643731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1982569355782574924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (495642338945643731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2114905146016949924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (528726286504237481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (33700821991856269 : Int) * 495642338945643731 * (2114905146016949924 : Int) = (33700821991856269 : Int) * 1982569355782574924 * (528726286504237481 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G030082P04AtanReduced - ((q11EdgeS003G030082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082P04AtanReduced * ((q11EdgeS003G030082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (33700821991856269) (2114905146016949924) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G030082P04AtanRatio = N3.frac (33700821991856269) (2114905146016949924) := rfl
  have hInt35 : (2114905146016949924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2114905146016949924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (33700821991856269 : Int) * 2114905146016949924 = (33700821991856269 : Int) * 2114905146016949924 := rfl
  have hBridge38 : ((q11EdgeS003G030082P04AtanReduced - ((q11EdgeS003G030082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082P04AtanReduced * ((q11EdgeS003G030082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G030082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G030082P04AtanDown_exact : rdn q11EdgeS003G030082P04AtanRatio = q11EdgeS003G030082P04AtanDown := by
  have hBridge1 : q11EdgeS003G030082P04AtanRatio = N3.frac (33700821991856269) (2114905146016949924) := rfl
  have hInt2 : 0 < (2114905146016949924 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (17520618225 : Int) * 2114905146016949924 ≤ (33700821991856269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 204245946673362844 rfl
  have hInt4 : (33700821991856269 : Int) * 1099511627776 < ((17520618225 : Int)+1) * 2114905146016949924 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1910659199343587079 rfl
  have hBridge5 : (rdn q11EdgeS003G030082P04AtanRatio) = N3.frac (17520618225) 1099511627776 := root129_rdn_cert (17520618225 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082P04AtanDown = N3.frac (17520618225) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17520618225 : Int) * 1099511627776 = (17520618225 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G030082P04AtanRatio) = q11EdgeS003G030082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G030082P04AtanUp_exact : rup q11EdgeS003G030082P04AtanRatio = q11EdgeS003G030082P04AtanUp := by
  have hBridge1 : q11EdgeS003G030082P04AtanRatio = N3.frac (33700821991856269) (2114905146016949924) := rfl
  have hInt2 : 0 < (2114905146016949924 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((17520618226 : Int)-1) * 2114905146016949924 < (33700821991856269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204245946673362843 rfl
  have hInt4 : (33700821991856269 : Int) * 1099511627776 ≤ (17520618226 : Int) * 2114905146016949924 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1910659199343587080 rfl
  have hBridge5 : (rup q11EdgeS003G030082P04AtanRatio) = N3.frac (17520618226) 1099511627776 := root129_rup_cert (17520618226 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082P04AtanUp = N3.frac (8760309113) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17520618226 : Int) * 549755813888 = (8760309113 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G030082P04AtanRatio) = q11EdgeS003G030082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G030082P04AtanH0 : Rat := ((18074219440180494274069079099036780172628574507374737986114898281324275080262925843937576991101577671467624214854871310507 : Rat) / (7 * 2 ^ 400))
def q11EdgeS003G030082P04AtanH1 : Rat := ((14949631699233273007853685228871988194328828495842432749189573911101175545845548395680736138973407 : Rat) / (21 * 2 ^ 320))
def q11EdgeS003G030082P04AtanH2 : Rat := ((12365686695512857581726099144781664660293906994631723011672759957256022807 : Rat) / (35 * 2 ^ 240))
def q11EdgeS003G030082P04AtanH3 : Rat := ((1461213058944411723514950848188532182682339266101 : Rat) / (7 * 2 ^ 160))
def q11EdgeS003G030082P04AtanH4 : Rat := ((1208674660654004100219301 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G030082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082P04AtanP1 : Rat := ((306972062986202150625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G030082P04AtanP2 : Rat := ((94231847454004860424976359397375187890625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G030082P04AtanP3 : Rat := ((28926544611956972779183713465779975916896925996497832275390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G030082P04AtanP4 : Rat := ((8879641074594842295765867844203207097446174606910799046304445419859521636962890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G030082P04AtanP5 : Rat := ((2725801739245395678639581843971564429138822432119128775826403097303376138795505276393241977691650390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G030082P04AtanP6 : Rat := ((836744983187536972899056476365150390954057237601921089194844587743726259106405137179749213419514202208795607089996337890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G030082P04AtanH6_exact : hsum (-q11EdgeS003G030082P04AtanDown ^ 2) 6 0 = q11EdgeS003G030082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G030082P04AtanDown = N3.frac (17520618225) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17520618225 : Int) * (17520618225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (306972062986202150625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanDown) = N3.frac (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P04AtanDown ^ 2) = (q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanDown) := pow_two q11EdgeS003G030082P04AtanDown
  have hBridge8 : (q11EdgeS003G030082P04AtanDown ^ 2) = N3.frac (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P04AtanDown ^ 2)) = N3.frac (-306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G030082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G030082P04AtanH5_exact : hsum (-q11EdgeS003G030082P04AtanDown ^ 2) 5 1 = q11EdgeS003G030082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G030082P04AtanDown = N3.frac (17520618225) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17520618225 : Int) * (17520618225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (306972062986202150625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanDown) = N3.frac (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P04AtanDown ^ 2) = (q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanDown) := pow_two q11EdgeS003G030082P04AtanDown
  have hBridge8 : (q11EdgeS003G030082P04AtanDown ^ 2) = N3.frac (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P04AtanDown ^ 2)) = N3.frac (-306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-306972062986202150625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P04AtanDown ^ 2)) * q11EdgeS003G030082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082P04AtanDown ^ 2)) * q11EdgeS003G030082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082P04AtanDown ^ 2)) * q11EdgeS003G030082P04AtanH6)) = q11EdgeS003G030082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P04AtanDown ^ 2) 5 0 q11EdgeS003G030082P04AtanH6 q11EdgeS003G030082P04AtanH5 q11EdgeS003G030082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5f0b8e1555e4f9d6 : q11EdgeS003G030082P04AtanH4 = N3.frac (1208674660654004100219301) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G030082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P04AtanH4_exact : hsum (-q11EdgeS003G030082P04AtanDown ^ 2) 4 2 = q11EdgeS003G030082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G030082P04AtanDown = N3.frac (17520618225) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17520618225 : Int) * (17520618225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (306972062986202150625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanDown) = N3.frac (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P04AtanDown ^ 2) = (q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanDown) := pow_two q11EdgeS003G030082P04AtanDown
  have hBridge8 : (q11EdgeS003G030082P04AtanDown ^ 2) = N3.frac (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P04AtanDown ^ 2)) = N3.frac (-306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P04AtanH4 = N3.frac (1208674660654004100219301) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5f0b8e1555e4f9d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-306972062986202150625 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-27906551180563831875 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P04AtanDown ^ 2)) * q11EdgeS003G030082P04AtanH5) = N3.frac (-27906551180563831875) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-27906551180563831875 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208674660654004100219301 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082P04AtanDown ^ 2)) * q11EdgeS003G030082P04AtanH5)) = N3.frac (1208674660654004100219301) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208674660654004100219301 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208674660654004100219301 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082P04AtanDown ^ 2)) * q11EdgeS003G030082P04AtanH5)) = q11EdgeS003G030082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P04AtanDown ^ 2) 4 1 q11EdgeS003G030082P04AtanH5 q11EdgeS003G030082P04AtanH4 q11EdgeS003G030082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_20c754fe10a3c58e : q11EdgeS003G030082P04AtanH3 = N3.frac (1461213058944411723514950848188532182682339266101) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G030082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P04AtanH3_exact : hsum (-q11EdgeS003G030082P04AtanDown ^ 2) 3 3 = q11EdgeS003G030082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G030082P04AtanDown = N3.frac (17520618225) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17520618225 : Int) * (17520618225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (306972062986202150625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanDown) = N3.frac (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P04AtanDown ^ 2) = (q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanDown) := pow_two q11EdgeS003G030082P04AtanDown
  have hBridge8 : (q11EdgeS003G030082P04AtanDown ^ 2) = N3.frac (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P04AtanDown ^ 2)) = N3.frac (-306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P04AtanH3 = N3.frac (1461213058944411723514950848188532182682339266101) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_20c754fe10a3c58e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P04AtanH4 = N3.frac (1208674660654004100219301) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5f0b8e1555e4f9d6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-306972062986202150625 : Int) * (1208674660654004100219301 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-41225483784456384104854932535833853370468125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P04AtanDown ^ 2)) * q11EdgeS003G030082P04AtanH4) = N3.frac (-41225483784456384104854932535833853370468125) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-41225483784456384104854932535833853370468125 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1461213058944411723514950848188532182682339266101 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082P04AtanDown ^ 2)) * q11EdgeS003G030082P04AtanH4)) = N3.frac (1461213058944411723514950848188532182682339266101) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1461213058944411723514950848188532182682339266101 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1461213058944411723514950848188532182682339266101 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082P04AtanDown ^ 2)) * q11EdgeS003G030082P04AtanH4)) = q11EdgeS003G030082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P04AtanDown ^ 2) 3 2 q11EdgeS003G030082P04AtanH4 q11EdgeS003G030082P04AtanH3 q11EdgeS003G030082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_84a7635f9d032b4d : q11EdgeS003G030082P04AtanH2 = N3.frac (12365686695512857581726099144781664660293906994631723011672759957256022807) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G030082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P04AtanH2_exact : hsum (-q11EdgeS003G030082P04AtanDown ^ 2) 2 4 = q11EdgeS003G030082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G030082P04AtanDown = N3.frac (17520618225) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17520618225 : Int) * (17520618225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (306972062986202150625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanDown) = N3.frac (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P04AtanDown ^ 2) = (q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanDown) := pow_two q11EdgeS003G030082P04AtanDown
  have hBridge8 : (q11EdgeS003G030082P04AtanDown ^ 2) = N3.frac (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P04AtanDown ^ 2)) = N3.frac (-306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P04AtanH2 = N3.frac (12365686695512857581726099144781664660293906994631723011672759957256022807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_84a7635f9d032b4d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P04AtanH3 = N3.frac (1461213058944411723514950848188532182682339266101) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_20c754fe10a3c58e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-306972062986202150625 : Int) * (1461213058944411723514950848188532182682339266101 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-448551587166545071396672083752990099696056699521939035696690358463125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P04AtanDown ^ 2)) * q11EdgeS003G030082P04AtanH3) = N3.frac (-448551587166545071396672083752990099696056699521939035696690358463125) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-448551587166545071396672083752990099696056699521939035696690358463125 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12365686695512857581726099144781664660293906994631723011672759957256022807 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082P04AtanDown ^ 2)) * q11EdgeS003G030082P04AtanH3)) = N3.frac (12365686695512857581726099144781664660293906994631723011672759957256022807) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12365686695512857581726099144781664660293906994631723011672759957256022807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12365686695512857581726099144781664660293906994631723011672759957256022807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082P04AtanDown ^ 2)) * q11EdgeS003G030082P04AtanH3)) = q11EdgeS003G030082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P04AtanDown ^ 2) 2 3 q11EdgeS003G030082P04AtanH3 q11EdgeS003G030082P04AtanH2 q11EdgeS003G030082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dde8efeb782cb4f5 : q11EdgeS003G030082P04AtanH1 = N3.frac (14949631699233273007853685228871988194328828495842432749189573911101175545845548395680736138973407) (((21 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G030082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P04AtanH1_exact : hsum (-q11EdgeS003G030082P04AtanDown ^ 2) 1 5 = q11EdgeS003G030082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G030082P04AtanDown = N3.frac (17520618225) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17520618225 : Int) * (17520618225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (306972062986202150625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanDown) = N3.frac (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P04AtanDown ^ 2) = (q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanDown) := pow_two q11EdgeS003G030082P04AtanDown
  have hBridge8 : (q11EdgeS003G030082P04AtanDown ^ 2) = N3.frac (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P04AtanDown ^ 2)) = N3.frac (-306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P04AtanH1 = N3.frac (14949631699233273007853685228871988194328828495842432749189573911101175545845548395680736138973407) (((21 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dde8efeb782cb4f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P04AtanH2 = N3.frac (12365686695512857581726099144781664660293906994631723011672759957256022807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_84a7635f9d032b4d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((7 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-306972062986202150625 : Int) * (12365686695512857581726099144781664660293906994631723011672759957256022807 : Int) * (((7 * 2 ^ 320 : Nat) : Int) : Int) = (-759184071032522970488904771625535963367720218045546813239114551454178206311818159999489860875 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P04AtanDown ^ 2)) * q11EdgeS003G030082P04AtanH2) = N3.frac (-759184071032522970488904771625535963367720218045546813239114551454178206311818159999489860875) (((7 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 320 : Nat) : Int) + (-759184071032522970488904771625535963367720218045546813239114551454178206311818159999489860875 : Int) * 3) * (((21 * 2 ^ 320 : Nat) : Int) : Int) = (14949631699233273007853685228871988194328828495842432749189573911101175545845548395680736138973407 : Int) * 3 * ((7 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082P04AtanDown ^ 2)) * q11EdgeS003G030082P04AtanH2)) = N3.frac (14949631699233273007853685228871988194328828495842432749189573911101175545845548395680736138973407) (((21 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt31 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt32 : (14949631699233273007853685228871988194328828495842432749189573911101175545845548395680736138973407 : Int) * ((21 * 2 ^ 320 : Nat) : Int) = (14949631699233273007853685228871988194328828495842432749189573911101175545845548395680736138973407 : Int) * ((21 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082P04AtanDown ^ 2)) * q11EdgeS003G030082P04AtanH2)) = q11EdgeS003G030082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P04AtanDown ^ 2) 1 4 q11EdgeS003G030082P04AtanH2 q11EdgeS003G030082P04AtanH1 q11EdgeS003G030082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dc29147809966958 : q11EdgeS003G030082P04AtanH0 = N3.frac (18074219440180494274069079099036780172628574507374737986114898281324275080262925843937576991101577671467624214854871310507) (((7 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G030082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P04AtanH0_exact : hsum (-q11EdgeS003G030082P04AtanDown ^ 2) 0 6 = q11EdgeS003G030082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G030082P04AtanDown = N3.frac (17520618225) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17520618225 : Int) * (17520618225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (306972062986202150625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanDown) = N3.frac (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P04AtanDown ^ 2) = (q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanDown) := pow_two q11EdgeS003G030082P04AtanDown
  have hBridge8 : (q11EdgeS003G030082P04AtanDown ^ 2) = N3.frac (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P04AtanDown ^ 2)) = N3.frac (-306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P04AtanH0 = N3.frac (18074219440180494274069079099036780172628574507374737986114898281324275080262925843937576991101577671467624214854871310507) (((7 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dc29147809966958
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P04AtanH1 = N3.frac (14949631699233273007853685228871988194328828495842432749189573911101175545845548395680736138973407) (((21 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dde8efeb782cb4f5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt22 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-306972062986202150625 : Int) * (14949631699233273007853685228871988194328828495842432749189573911101175545845548395680736138973407 : Int) * (((7 * 2 ^ 400 : Nat) : Int) : Int) = (-1529706427865853522355104984302947679366042429826603699717214460258273854962518469940481859387148583697988954361143125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((21 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P04AtanDown ^ 2)) * q11EdgeS003G030082P04AtanH1) = N3.frac (-1529706427865853522355104984302947679366042429826603699717214460258273854962518469940481859387148583697988954361143125) (((7 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 400 : Nat) : Int) + (-1529706427865853522355104984302947679366042429826603699717214460258273854962518469940481859387148583697988954361143125 : Int) * 1) * (((7 * 2 ^ 400 : Nat) : Int) : Int) = (18074219440180494274069079099036780172628574507374737986114898281324275080262925843937576991101577671467624214854871310507 : Int) * 1 * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082P04AtanDown ^ 2)) * q11EdgeS003G030082P04AtanH1)) = N3.frac (18074219440180494274069079099036780172628574507374737986114898281324275080262925843937576991101577671467624214854871310507) (((7 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (18074219440180494274069079099036780172628574507374737986114898281324275080262925843937576991101577671467624214854871310507 : Int) * ((7 * 2 ^ 400 : Nat) : Int) = (18074219440180494274069079099036780172628574507374737986114898281324275080262925843937576991101577671467624214854871310507 : Int) * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082P04AtanDown ^ 2)) * q11EdgeS003G030082P04AtanH1)) = q11EdgeS003G030082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P04AtanDown ^ 2) 0 5 q11EdgeS003G030082P04AtanH1 q11EdgeS003G030082P04AtanH0 q11EdgeS003G030082P04AtanH1_exact hBridge33
theorem q11EdgeS003G030082P04AtanP0_exact : (q11EdgeS003G030082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G030082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G030082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_437d2b5c46aa1ad7 : q11EdgeS003G030082P04AtanP1 = N3.frac (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G030082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P04AtanP1_exact : (q11EdgeS003G030082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G030082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G030082P04AtanP1 = N3.frac (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_437d2b5c46aa1ad7
  have hBridge2 : q11EdgeS003G030082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082P04AtanDown = N3.frac (17520618225) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17520618225 : Int) * (17520618225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (306972062986202150625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanDown) = N3.frac (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P04AtanDown ^ 2) = (q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanDown) := pow_two q11EdgeS003G030082P04AtanDown
  have hBridge10 : (q11EdgeS003G030082P04AtanDown ^ 2) = N3.frac (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (306972062986202150625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (306972062986202150625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P04AtanP0 * (q11EdgeS003G030082P04AtanDown ^ 2)) = N3.frac (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (306972062986202150625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (306972062986202150625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P04AtanP0 * (q11EdgeS003G030082P04AtanDown ^ 2)) = q11EdgeS003G030082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P04AtanDown ^ 2) 0 q11EdgeS003G030082P04AtanP0 q11EdgeS003G030082P04AtanP1 q11EdgeS003G030082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_036d0c56f5a154e3 : q11EdgeS003G030082P04AtanP2 = N3.frac (94231847454004860424976359397375187890625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G030082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P04AtanP2_exact : (q11EdgeS003G030082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G030082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G030082P04AtanP2 = N3.frac (94231847454004860424976359397375187890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_036d0c56f5a154e3
  have hBridge2 : q11EdgeS003G030082P04AtanP1 = N3.frac (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_437d2b5c46aa1ad7
  have hBridge3 : q11EdgeS003G030082P04AtanDown = N3.frac (17520618225) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17520618225 : Int) * (17520618225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (306972062986202150625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanDown) = N3.frac (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P04AtanDown ^ 2) = (q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanDown) := pow_two q11EdgeS003G030082P04AtanDown
  have hBridge10 : (q11EdgeS003G030082P04AtanDown ^ 2) = N3.frac (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (306972062986202150625 : Int) * (306972062986202150625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (94231847454004860424976359397375187890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P04AtanP1 * (q11EdgeS003G030082P04AtanDown ^ 2)) = N3.frac (94231847454004860424976359397375187890625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94231847454004860424976359397375187890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (94231847454004860424976359397375187890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P04AtanP1 * (q11EdgeS003G030082P04AtanDown ^ 2)) = q11EdgeS003G030082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P04AtanDown ^ 2) 1 q11EdgeS003G030082P04AtanP1 q11EdgeS003G030082P04AtanP2 q11EdgeS003G030082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_80f44451fd339eb3 : q11EdgeS003G030082P04AtanP3 = N3.frac (28926544611956972779183713465779975916896925996497832275390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G030082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P04AtanP3_exact : (q11EdgeS003G030082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G030082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G030082P04AtanP3 = N3.frac (28926544611956972779183713465779975916896925996497832275390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_80f44451fd339eb3
  have hBridge2 : q11EdgeS003G030082P04AtanP2 = N3.frac (94231847454004860424976359397375187890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_036d0c56f5a154e3
  have hBridge3 : q11EdgeS003G030082P04AtanDown = N3.frac (17520618225) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17520618225 : Int) * (17520618225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (306972062986202150625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanDown) = N3.frac (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P04AtanDown ^ 2) = (q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanDown) := pow_two q11EdgeS003G030082P04AtanDown
  have hBridge10 : (q11EdgeS003G030082P04AtanDown ^ 2) = N3.frac (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94231847454004860424976359397375187890625 : Int) * (306972062986202150625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (28926544611956972779183713465779975916896925996497832275390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P04AtanP2 * (q11EdgeS003G030082P04AtanDown ^ 2)) = N3.frac (28926544611956972779183713465779975916896925996497832275390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28926544611956972779183713465779975916896925996497832275390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (28926544611956972779183713465779975916896925996497832275390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P04AtanP2 * (q11EdgeS003G030082P04AtanDown ^ 2)) = q11EdgeS003G030082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P04AtanDown ^ 2) 2 q11EdgeS003G030082P04AtanP2 q11EdgeS003G030082P04AtanP3 q11EdgeS003G030082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5626bc8ab24d311f : q11EdgeS003G030082P04AtanP4 = N3.frac (8879641074594842295765867844203207097446174606910799046304445419859521636962890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G030082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P04AtanP4_exact : (q11EdgeS003G030082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G030082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G030082P04AtanP4 = N3.frac (8879641074594842295765867844203207097446174606910799046304445419859521636962890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5626bc8ab24d311f
  have hBridge2 : q11EdgeS003G030082P04AtanP3 = N3.frac (28926544611956972779183713465779975916896925996497832275390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_80f44451fd339eb3
  have hBridge3 : q11EdgeS003G030082P04AtanDown = N3.frac (17520618225) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17520618225 : Int) * (17520618225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (306972062986202150625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanDown) = N3.frac (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P04AtanDown ^ 2) = (q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanDown) := pow_two q11EdgeS003G030082P04AtanDown
  have hBridge10 : (q11EdgeS003G030082P04AtanDown ^ 2) = N3.frac (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28926544611956972779183713465779975916896925996497832275390625 : Int) * (306972062986202150625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8879641074594842295765867844203207097446174606910799046304445419859521636962890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P04AtanP3 * (q11EdgeS003G030082P04AtanDown ^ 2)) = N3.frac (8879641074594842295765867844203207097446174606910799046304445419859521636962890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8879641074594842295765867844203207097446174606910799046304445419859521636962890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8879641074594842295765867844203207097446174606910799046304445419859521636962890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P04AtanP3 * (q11EdgeS003G030082P04AtanDown ^ 2)) = q11EdgeS003G030082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P04AtanDown ^ 2) 3 q11EdgeS003G030082P04AtanP3 q11EdgeS003G030082P04AtanP4 q11EdgeS003G030082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b4220bfb1b872440 : q11EdgeS003G030082P04AtanP5 = N3.frac (2725801739245395678639581843971564429138822432119128775826403097303376138795505276393241977691650390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G030082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P04AtanP5_exact : (q11EdgeS003G030082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G030082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G030082P04AtanP5 = N3.frac (2725801739245395678639581843971564429138822432119128775826403097303376138795505276393241977691650390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b4220bfb1b872440
  have hBridge2 : q11EdgeS003G030082P04AtanP4 = N3.frac (8879641074594842295765867844203207097446174606910799046304445419859521636962890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5626bc8ab24d311f
  have hBridge3 : q11EdgeS003G030082P04AtanDown = N3.frac (17520618225) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17520618225 : Int) * (17520618225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (306972062986202150625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanDown) = N3.frac (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P04AtanDown ^ 2) = (q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanDown) := pow_two q11EdgeS003G030082P04AtanDown
  have hBridge10 : (q11EdgeS003G030082P04AtanDown ^ 2) = N3.frac (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8879641074594842295765867844203207097446174606910799046304445419859521636962890625 : Int) * (306972062986202150625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2725801739245395678639581843971564429138822432119128775826403097303376138795505276393241977691650390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P04AtanP4 * (q11EdgeS003G030082P04AtanDown ^ 2)) = N3.frac (2725801739245395678639581843971564429138822432119128775826403097303376138795505276393241977691650390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2725801739245395678639581843971564429138822432119128775826403097303376138795505276393241977691650390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2725801739245395678639581843971564429138822432119128775826403097303376138795505276393241977691650390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P04AtanP4 * (q11EdgeS003G030082P04AtanDown ^ 2)) = q11EdgeS003G030082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P04AtanDown ^ 2) 4 q11EdgeS003G030082P04AtanP4 q11EdgeS003G030082P04AtanP5 q11EdgeS003G030082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d97390c3101f2ab8 : q11EdgeS003G030082P04AtanP6 = N3.frac (836744983187536972899056476365150390954057237601921089194844587743726259106405137179749213419514202208795607089996337890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G030082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P04AtanP6_exact : (q11EdgeS003G030082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G030082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G030082P04AtanP6 = N3.frac (836744983187536972899056476365150390954057237601921089194844587743726259106405137179749213419514202208795607089996337890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d97390c3101f2ab8
  have hBridge2 : q11EdgeS003G030082P04AtanP5 = N3.frac (2725801739245395678639581843971564429138822432119128775826403097303376138795505276393241977691650390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b4220bfb1b872440
  have hBridge3 : q11EdgeS003G030082P04AtanDown = N3.frac (17520618225) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17520618225 : Int) * (17520618225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (306972062986202150625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanDown) = N3.frac (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P04AtanDown ^ 2) = (q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanDown) := pow_two q11EdgeS003G030082P04AtanDown
  have hBridge10 : (q11EdgeS003G030082P04AtanDown ^ 2) = N3.frac (306972062986202150625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2725801739245395678639581843971564429138822432119128775826403097303376138795505276393241977691650390625 : Int) * (306972062986202150625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (836744983187536972899056476365150390954057237601921089194844587743726259106405137179749213419514202208795607089996337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P04AtanP5 * (q11EdgeS003G030082P04AtanDown ^ 2)) = N3.frac (836744983187536972899056476365150390954057237601921089194844587743726259106405137179749213419514202208795607089996337890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (836744983187536972899056476365150390954057237601921089194844587743726259106405137179749213419514202208795607089996337890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (836744983187536972899056476365150390954057237601921089194844587743726259106405137179749213419514202208795607089996337890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P04AtanP5 * (q11EdgeS003G030082P04AtanDown ^ 2)) = q11EdgeS003G030082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P04AtanDown ^ 2) 5 q11EdgeS003G030082P04AtanP5 q11EdgeS003G030082P04AtanP6 q11EdgeS003G030082P04AtanP5_exact hBridge19
def q11EdgeS003G030082P04AtanSeries : QI := ⟨((4976820561758118364794945103225181101474208230536533850048384041252373765861553193849266568222259571829708296401680725211473126371129620923502613603035757225 : Rat) / (91 * 2 ^ 520)), ((4976820562042197482873905640332536029689709675919447786530621033405804548422487048707106154440153377765335937725598918914947249688579719717057463959951131991 : Rat) / (91 * 2 ^ 520))⟩
def q11EdgeS003G030082P04AtanShifted : QI := ⟨((38860076876712186726939156259663876189326100422985455783417485423115539128634231393480424717748933836169612552842333606680419832707648917590502620301102809025595637720416701 : Rat) / (43392181396484375 * 2 ^ 520)), ((38860076876847646206606656337950638623464805875951821940593386647474322647814448196861259304801794337782648026009805758535129499748509502266736365525526021722121324258393667 : Rat) / (43392181396484375 * 2 ^ 520))⟩
def q11EdgeS003G030082P04AtanPositive : QI := ⟨((195093185531844241974938481317255406396024414466794910967364010591643022343950214960801427035601108202486814862857397215305569646309390451340372442339271393868635440712778173 : Rat) / (43392181396484375 * 2 ^ 520)), ((195093185531979701455350677758838541105591120575789555931669197881476603102737880550424132061336032165335794282029012562912106033989270952171203113427883533484793367277338179 : Rat) / (43392181396484375 * 2 ^ 520))⟩
def q11EdgeS003G030082P04AtanValue : QI := ⟨((720116401007 : Rat) / 549755813888), ((45007275063 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_5cb0987cbe8f853b : q11EdgeS003G030082P04AtanSeries.lo = N3.frac (4976820561758118364794945103225181101474208230536533850048384041252373765861553193849266568222259571829708296401680725211473126371129620923502613603035757225) (((91 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d25c545ba71f2948 : q11EdgeS003G030082P04AtanSeries.hi = N3.frac (4976820562042197482873905640332536029689709675919447786530621033405804548422487048707106154440153377765335937725598918914947249688579719717057463959951131991) (((91 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P04AtanSeries_exact : atser q11EdgeS003G030082P04AtanRatio = q11EdgeS003G030082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G030082P04AtanRatio q11EdgeS003G030082P04AtanDown q11EdgeS003G030082P04AtanUp q11EdgeS003G030082P04AtanH0 q11EdgeS003G030082P04AtanP6 q11EdgeS003G030082P04AtanSeries
    q11EdgeS003G030082P04AtanDown_exact q11EdgeS003G030082P04AtanUp_exact q11EdgeS003G030082P04AtanH0_exact q11EdgeS003G030082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P04AtanDown = N3.frac (17520618225) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G030082P04AtanUp = N3.frac (8760309113) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G030082P04AtanH0 = N3.frac (18074219440180494274069079099036780172628574507374737986114898281324275080262925843937576991101577671467624214854871310507) (((7 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dc29147809966958
  have hBridge7 : q11EdgeS003G030082P04AtanP6 = N3.frac (836744983187536972899056476365150390954057237601921089194844587743726259106405137179749213419514202208795607089996337890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d97390c3101f2ab8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (17520618225 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17520618225 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G030082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt14 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt15 : (17520618225 : Int) * (18074219440180494274069079099036780172628574507374737986114898281324275080262925843937576991101577671467624214854871310507 : Int) * (((7 * 2 ^ 440 : Nat) : Int) : Int) = (316671498526275665267762852171550390637874848669680231264124483771791271106167956333116217192634964576968719316237574012898578190075 : Int) * 1099511627776 * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanH0) = N3.frac (316671498526275665267762852171550390637874848669680231264124483771791271106167956333116217192634964576968719316237574012898578190075) (((7 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17520618225 : Int) * (836744983187536972899056476365150390954057237601921089194844587743726259106405137179749213419514202208795607089996337890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (14660289402112878880236539985107535694615530374821373930359044660065341924710754060705139169567355101865759568880929052829742431640625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanP6) = N3.frac (14660289402112878880236539985107535694615530374821373930359044660065341924710754060705139169567355101865759568880929052829742431640625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (14660289402112878880236539985107535694615530374821373930359044660065341924710754060705139169567355101865759568880929052829742431640625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (14660289402112878880236539985107535694615530374821373930359044660065341924710754060705139169567355101865759568880929052829742431640625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanP6) / (13 : Rat)) = N3.frac (14660289402112878880236539985107535694615530374821373930359044660065341924710754060705139169567355101865759568880929052829742431640625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt32 : ((316671498526275665267762852171550390637874848669680231264124483771791271106167956333116217192634964576968719316237574012898578190075 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (14660289402112878880236539985107535694615530374821373930359044660065341924710754060705139169567355101865759568880929052829742431640625 : Int) * ((7 * 2 ^ 440 : Nat) : Int)) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (4976820561758118364794945103225181101474208230536533850048384041252373765861553193849266568222259571829708296401680725211473126371129620923502613603035757225 : Int) * ((7 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanH0) - ((q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanP6) / (13 : Rat))) = N3.frac (4976820561758118364794945103225181101474208230536533850048384041252373765861553193849266568222259571829708296401680725211473126371129620923502613603035757225) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt37 : ((316671498526275665267762852171550390637874848669680231264124483771791271106167956333116217192634964576968719316237574012898578190075 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (14660289402112878880236539985107535694615530374821373930359044660065341924710754060705139169567355101865759568880929052829742431640625 : Int) * ((7 * 2 ^ 440 : Nat) : Int)) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (4976820561758118364795150347276810681778531542096325355548108658677621265096578220474507483009205522386558168350054668182899247005093953930242229997078725975 : Int) * ((7 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanH0) + ((q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanP6) / (13 : Rat))) = N3.frac (4976820561758118364795150347276810681778531542096325355548108658677621265096578220474507483009205522386558168350054668182899247005093953930242229997078725975) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8760309113 : Int) * 1099511627776 - (17520618225 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G030082P04AtanUp - q11EdgeS003G030082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt47 : ((4976820561758118364795150347276810681778531542096325355548108658677621265096578220474507483009205522386558168350054668182899247005093953930242229997078725975 : Int) * 1099511627776 + (1 : Int) * ((91 * 2 ^ 520 : Nat) : Int)) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (4976820562042197482873905640332536029689709675919447786530621033405804548422487048707106154440153377765335937725598918914947249688579719717057463959951131991 : Int) * ((91 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanH0) + ((q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G030082P04AtanUp - q11EdgeS003G030082P04AtanDown)) = N3.frac (4976820562042197482873905640332536029689709675919447786530621033405804548422487048707106154440153377765335937725598918914947249688579719717057463959951131991) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G030082P04AtanSeries.lo = N3.frac (4976820561758118364794945103225181101474208230536533850048384041252373765861553193849266568222259571829708296401680725211473126371129620923502613603035757225) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5cb0987cbe8f853b
  have hBridge52 : q11EdgeS003G030082P04AtanSeries.hi = N3.frac (4976820562042197482873905640332536029689709675919447786530621033405804548422487048707106154440153377765335937725598918914947249688579719717057463959951131991) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d25c545ba71f2948
  have hInt53 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt54 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt55 : (4976820561758118364794945103225181101474208230536533850048384041252373765861553193849266568222259571829708296401680725211473126371129620923502613603035757225 : Int) * ((91 * 2 ^ 520 : Nat) : Int) = (4976820561758118364794945103225181101474208230536533850048384041252373765861553193849266568222259571829708296401680725211473126371129620923502613603035757225 : Int) * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanH0) - ((q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanP6) / (13 : Rat))) = q11EdgeS003G030082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt58 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt59 : (4976820562042197482873905640332536029689709675919447786530621033405804548422487048707106154440153377765335937725598918914947249688579719717057463959951131991 : Int) * ((91 * 2 ^ 520 : Nat) : Int) = (4976820562042197482873905640332536029689709675919447786530621033405804548422487048707106154440153377765335937725598918914947249688579719717057463959951131991 : Int) * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanH0) + ((q11EdgeS003G030082P04AtanDown * q11EdgeS003G030082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G030082P04AtanUp - q11EdgeS003G030082P04AtanDown)) = q11EdgeS003G030082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c7d5b2479810c042 : q11EdgeS003G030082P04AtanShifted.lo = N3.frac (38860076876712186726939156259663876189326100422985455783417485423115539128634231393480424717748933836169612552842333606680419832707648917590502620301102809025595637720416701) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_058963cda09d31db : q11EdgeS003G030082P04AtanShifted.hi = N3.frac (38860076876847646206606656337950638623464805875951821940593386647474322647814448196861259304801794337782648026009805758535129499748509502266736365525526021722121324258393667) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P04AtanShifted_exact : atanS q11EdgeS003G030082P04AtanReduced = q11EdgeS003G030082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G030082P04AtanReduced q11EdgeS003G030082P04AtanRatio q11EdgeS003G030082P04AtanIndex q11EdgeS003G030082P04AtanSeries q11EdgeS003G030082P04AtanShifted
    q11EdgeS003G030082P04AtanIndex_exact q11EdgeS003G030082P04AtanRatio_exact q11EdgeS003G030082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G030082P04AtanSeries.lo = N3.frac (4976820561758118364794945103225181101474208230536533850048384041252373765861553193849266568222259571829708296401680725211473126371129620923502613603035757225) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5cb0987cbe8f853b
  have hBridge9 : q11EdgeS003G030082P04AtanSeries.hi = N3.frac (4976820562042197482873905640332536029689709675919447786530621033405804548422487048707106154440153377765335937725598918914947249688579719717057463959951131991) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d25c545ba71f2948
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt12 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((244978663126864154172 : Int) * ((91 * 2 ^ 520 : Nat) : Int) + (4976820561758118364794945103225181101474208230536533850048384041252373765861553193849266568222259571829708296401680725211473126371129620923502613603035757225 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (38860076876712186726939156259663876189326100422985455783417485423115539128634231393480424717748933836169612552842333606680419832707648917590502620301102809025595637720416701 : Int) * 1000000000000000000000 * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G030082P04AtanSeries.lo) = N3.frac (38860076876712186726939156259663876189326100422985455783417485423115539128634231393480424717748933836169612552842333606680419832707648917590502620301102809025595637720416701) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt17 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : ((244978663126864154174 : Int) * ((91 * 2 ^ 520 : Nat) : Int) + (4976820562042197482873905640332536029689709675919447786530621033405804548422487048707106154440153377765335937725598918914947249688579719717057463959951131991 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (38860076876847646206606656337950638623464805875951821940593386647474322647814448196861259304801794337782648026009805758535129499748509502266736365525526021722121324258393667 : Int) * 1000000000000000000000 * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G030082P04AtanSeries.hi) = N3.frac (38860076876847646206606656337950638623464805875951821940593386647474322647814448196861259304801794337782648026009805758535129499748509502266736365525526021722121324258393667) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G030082P04AtanShifted.lo = N3.frac (38860076876712186726939156259663876189326100422985455783417485423115539128634231393480424717748933836169612552842333606680419832707648917590502620301102809025595637720416701) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7d5b2479810c042
  have hBridge21 : q11EdgeS003G030082P04AtanShifted.hi = N3.frac (38860076876847646206606656337950638623464805875951821940593386647474322647814448196861259304801794337782648026009805758535129499748509502266736365525526021722121324258393667) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_058963cda09d31db
  have hInt22 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (38860076876712186726939156259663876189326100422985455783417485423115539128634231393480424717748933836169612552842333606680419832707648917590502620301102809025595637720416701 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (38860076876712186726939156259663876189326100422985455783417485423115539128634231393480424717748933836169612552842333606680419832707648917590502620301102809025595637720416701 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G030082P04AtanSeries.lo) = q11EdgeS003G030082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt27 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt28 : (38860076876847646206606656337950638623464805875951821940593386647474322647814448196861259304801794337782648026009805758535129499748509502266736365525526021722121324258393667 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (38860076876847646206606656337950638623464805875951821940593386647474322647814448196861259304801794337782648026009805758535129499748509502266736365525526021722121324258393667 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G030082P04AtanSeries.hi) = q11EdgeS003G030082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G030082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_80f15c26a2532a65 : q11EdgeS003G030082P04AtanPositive.lo = N3.frac (195093185531844241974938481317255406396024414466794910967364010591643022343950214960801427035601108202486814862857397215305569646309390451340372442339271393868635440712778173) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df971203cf025f4e : q11EdgeS003G030082P04AtanPositive.hi = N3.frac (195093185531979701455350677758838541105591120575789555931669197881476603102737880550424132061336032165335794282029012562912106033989270952171203113427883533484793367277338179) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P04AtanPositive_exact : atanP q11EdgeS003G030082P04AtanMagnitude = q11EdgeS003G030082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G030082P04AtanMagnitude q11EdgeS003G030082P04AtanReduced q11EdgeS003G030082P04AtanShifted q11EdgeS003G030082P04AtanPositive
    q11EdgeS003G030082P04AtanReduced_exact q11EdgeS003G030082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P04AtanMagnitude = N3.frac (495642338945643731) (132335790234375000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt7 : (1 : Int) * 132335790234375000 < (495642338945643731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363306548711268730 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G030082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G030082P04AtanShifted.lo = N3.frac (38860076876712186726939156259663876189326100422985455783417485423115539128634231393480424717748933836169612552842333606680419832707648917590502620301102809025595637720416701) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7d5b2479810c042
  have hBridge24 : q11EdgeS003G030082P04AtanShifted.hi = N3.frac (38860076876847646206606656337950638623464805875951821940593386647474322647814448196861259304801794337782648026009805758535129499748509502266736365525526021722121324258393667) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_058963cda09d31db
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt32 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt33 : ((157079632679489661923 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) - (38860076876847646206606656337950638623464805875951821940593386647474322647814448196861259304801794337782648026009805758535129499748509502266736365525526021722121324258393667 : Int) * 100000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (195093185531844241974938481317255406396024414466794910967364010591643022343950214960801427035601108202486814862857397215305569646309390451340372442339271393868635440712778173 : Int) * 100000000000000000000 * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G030082P04AtanShifted.hi) = N3.frac (195093185531844241974938481317255406396024414466794910967364010591643022343950214960801427035601108202486814862857397215305569646309390451340372442339271393868635440712778173) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt42 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt43 : ((314159265358979323847 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) - (38860076876712186726939156259663876189326100422985455783417485423115539128634231393480424717748933836169612552842333606680419832707648917590502620301102809025595637720416701 : Int) * 200000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (195093185531979701455350677758838541105591120575789555931669197881476603102737880550424132061336032165335794282029012562912106033989270952171203113427883533484793367277338179 : Int) * 200000000000000000000 * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G030082P04AtanShifted.lo) = N3.frac (195093185531979701455350677758838541105591120575789555931669197881476603102737880550424132061336032165335794282029012562912106033989270952171203113427883533484793367277338179) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G030082P04AtanPositive.lo = N3.frac (195093185531844241974938481317255406396024414466794910967364010591643022343950214960801427035601108202486814862857397215305569646309390451340372442339271393868635440712778173) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80f15c26a2532a65
  have hBridge46 : q11EdgeS003G030082P04AtanPositive.hi = N3.frac (195093185531979701455350677758838541105591120575789555931669197881476603102737880550424132061336032165335794282029012562912106033989270952171203113427883533484793367277338179) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df971203cf025f4e
  have hInt47 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt48 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt49 : (195093185531844241974938481317255406396024414466794910967364010591643022343950214960801427035601108202486814862857397215305569646309390451340372442339271393868635440712778173 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (195093185531844241974938481317255406396024414466794910967364010591643022343950214960801427035601108202486814862857397215305569646309390451340372442339271393868635440712778173 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G030082P04AtanShifted.hi) = q11EdgeS003G030082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt52 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt53 : (195093185531979701455350677758838541105591120575789555931669197881476603102737880550424132061336032165335794282029012562912106033989270952171203113427883533484793367277338179 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (195093185531979701455350677758838541105591120575789555931669197881476603102737880550424132061336032165335794282029012562912106033989270952171203113427883533484793367277338179 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G030082P04AtanShifted.lo) = q11EdgeS003G030082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G030082P04AtanValue_exact : atanI q11EdgeS003G030082P04AtanArgument = q11EdgeS003G030082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G030082P04AtanArgument q11EdgeS003G030082P04AtanMagnitude q11EdgeS003G030082P04AtanPositive q11EdgeS003G030082P04AtanValue
    q11EdgeS003G030082P04AtanMagnitude_exact q11EdgeS003G030082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P04AtanArgument = N3.frac (495642338945643731) (132335790234375000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt7 : (0 : Int) * 132335790234375000 ≤ (495642338945643731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 495642338945643731 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G030082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082P04AtanPositive.lo = N3.frac (195093185531844241974938481317255406396024414466794910967364010591643022343950214960801427035601108202486814862857397215305569646309390451340372442339271393868635440712778173) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80f15c26a2532a65
  have hBridge10 : q11EdgeS003G030082P04AtanPositive.hi = N3.frac (195093185531979701455350677758838541105591120575789555931669197881476603102737880550424132061336032165335794282029012562912106033989270952171203113427883533484793367277338179) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df971203cf025f4e
  have hInt11 : 0 < ((43392181396484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt12 : (1440232802014 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) ≤ (195093185531844241974938481317255406396024414466794910967364010591643022343950214960801427035601108202486814862857397215305569646309390451340372442339271393868635440712778173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 129245224970565401509219200544175717796416919609696730510645393424313385613720888260054048156603376051395321545941514226285158680841257123125482472287267330029870678433333248 rfl
  have hInt13 : (195093185531844241974938481317255406396024414466794910967364010591643022343950214960801427035601108202486814862857397215305569646309390451340372442339271393868635440712778173 : Int) * 1099511627776 < ((1440232802014 : Int)+1) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19694047688709053576380930661480043629440293485262717410844363824060702122691803987134741044225263098970022581862469004634226491996528260800965533029340669970129321566666751 rfl
  have hBridge14 : (rdn q11EdgeS003G030082P04AtanPositive.lo) = N3.frac (1440232802014) 1099511627776 := root129_rdn_cert (1440232802014 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((43392181396484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt16 : ((1440232802016 : Int)-1) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) < (195093185531979701455350677758838541105591120575789555931669197881476603102737880550424132061336032165335794282029012562912106033989270952171203113427883533484793367277338179 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 129245226116996243352166408282893989925865066085135176474621912417318706674511412546967476039444648534735789760344420190646174981672223314065430033046636998114314428721659903 rfl
  have hInt17 : (195093185531979701455350677758838541105591120575789555931669197881476603102737880550424132061336032165335794282029012562912106033989270952171203113427883533484793367277338179 : Int) * 1099511627776 ≤ (1440232802016 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19694046542278211733433722922761771499992147009824271446867844831055381061901279700221313161383990615629554367459563040273210191165562069861017972269971001885685571278340096 rfl
  have hBridge18 : (rup q11EdgeS003G030082P04AtanPositive.hi) = N3.frac (1440232802016) 1099511627776 := root129_rup_cert (1440232802016 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G030082P04AtanValue.lo = N3.frac (720116401007) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G030082P04AtanValue.hi = N3.frac (45007275063) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1440232802014 : Int) * 549755813888 = (720116401007 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G030082P04AtanPositive.lo) = q11EdgeS003G030082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1440232802016 : Int) * 34359738368 = (45007275063 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G030082P04AtanPositive.hi) = q11EdgeS003G030082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G030082P04 : EV := ⟨⟨((-286335314653 : Rat) / 1099511627776), ((-286335314629 : Rat) / 1099511627776)⟩, ⟨((532348021297 : Rat) / 1099511627776), ((532348021311 : Rat) / 1099511627776)⟩, ⟨((720116401007 : Rat) / 549755813888), ((45007275063 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS003G030082P04AtU_exact : edge q11EdgeS003G030082P04U q11EdgeS003G030082Y = q11EdgeS003G030082P04 := by
  refine q11Edge082_exact q11EdgeS003G030082P04U q11EdgeS003G030082Y q11EdgeS003G030082P04LogArgument q11EdgeS003G030082P04AtanArgument q11EdgeS003G030082P04LogValue q11EdgeS003G030082P04AtanValue q11EdgeS003G030082P04
    q11EdgeS003G030082P04LogArgument_exact q11EdgeS003G030082P04AtanArgument_exact q11EdgeS003G030082P04LogValue_exact q11EdgeS003G030082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P04U = N3.frac (495642338945643731) (316118710728845000) := rfl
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
  have hInt18 : (0 : Int) * 316118710728845000 ≤ (495642338945643731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 495642338945643731 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G030082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63223742145769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63223742145768 rfl
  have hInt22 : (0 : Int) * 63223742145769 ≤ (26467158046875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26467158046875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G030082P04LogValue.lo = N3.frac (532348021297) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G030082P04LogValue.hi = N3.frac (532348021311) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (532348021297 : Int) * (1099511627776 : Int) = (532348021297 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P04LogValue.lo) = N3.frac (532348021297) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (532348021311 : Int) * (1099511627776 : Int) = (532348021311 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P04LogValue.hi) = N3.frac (532348021311) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G030082P04AtanValue.lo = N3.frac (720116401007) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G030082P04AtanValue.hi = N3.frac (45007275063) (34359738368) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((532348021297 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-567163606479 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P04LogValue.lo) - (1 : Rat)) = N3.frac (-567163606479) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (495642338945643731 : Int) * (-567163606479 : Int) * (347576198203922841306398720000 : Int) = (-281110296480098216820217333149 : Int) * 316118710728845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P04LogValue.lo) - (1 : Rat))) = N3.frac (-281110296480098216820217333149) (347576198203922841306398720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (34757619820392284130639872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26467158046875 : Int) * (720116401007 : Int) * (34757619820392284130639872 : Int) = (19059434597599084403203125 : Int) * 63223742145769 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G030082Y * q11EdgeS003G030082P04AtanValue.lo) = N3.frac (19059434597599084403203125) (34757619820392284130639872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (34757619820392284130639872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-281110296480098216820217333149 : Int) * 34757619820392284130639872 + (19059434597599084403203125 : Int) * 347576198203922841306398720000) * (347576198203922841306398720000 : Int) = (-90515950504107372788186083149 : Int) * 347576198203922841306398720000 * 34757619820392284130639872 := rfl
  have hBridge57 : ((q11EdgeS003G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P04AtanValue.lo)) = N3.frac (-90515950504107372788186083149) (347576198203922841306398720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((532348021311 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-567163606465 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P04LogValue.hi) - (1 : Rat)) = N3.frac (-567163606465) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (69515239640784568261279744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (495642338945643731 : Int) * (-567163606465 : Int) * (69515239640784568261279744000 : Int) = (-56222059294631844814995664183 : Int) * 316118710728845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P04LogValue.hi) - (1 : Rat))) = N3.frac (-56222059294631844814995664183) (69515239640784568261279744000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2172351238774517758164992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26467158046875 : Int) * (45007275063 : Int) * (2172351238774517758164992 : Int) = (1191214662351596972578125 : Int) * 63223742145769 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS003G030082Y * q11EdgeS003G030082P04AtanValue.hi) = N3.frac (1191214662351596972578125) (2172351238774517758164992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (69515239640784568261279744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2172351238774517758164992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (69515239640784568261279744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-56222059294631844814995664183 : Int) * 2172351238774517758164992 + (1191214662351596972578125 : Int) * 69515239640784568261279744000) * (69515239640784568261279744000 : Int) = (-18103190099380741692495664183 : Int) * 69515239640784568261279744000 * 2172351238774517758164992 := rfl
  have hBridge77 : ((q11EdgeS003G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P04AtanValue.hi)) = N3.frac (-18103190099380741692495664183) (69515239640784568261279744000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (347576198203922841306398720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-286335314653 : Int) * 347576198203922841306398720000 ≤ (-90515950504107372788186083149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150794996180135127929770213376 rfl
  have hInt80 : (-90515950504107372788186083149 : Int) * 1099511627776 < ((-286335314653 : Int)+1) * 347576198203922841306398720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196781202023787713376628506623 rfl
  have hBridge81 : (rdn ((q11EdgeS003G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P04AtanValue.lo))) = N3.frac (-286335314653) 1099511627776 := root129_rdn_cert (-286335314653 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (69515239640784568261279744000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-286335314629 : Int)-1) * 69515239640784568261279744000 < (-18103190099380741692495664183 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15411025240150575013263572991 rfl
  have hInt84 : (-18103190099380741692495664183 : Int) * 1099511627776 ≤ (-286335314629 : Int) * 69515239640784568261279744000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54104214400633993248016171008 rfl
  have hBridge85 : (rup ((q11EdgeS003G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P04AtanValue.hi))) = N3.frac (-286335314629) 1099511627776 := root129_rup_cert (-286335314629 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G030082P04.g.lo = N3.frac (-286335314653) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-286335314653 : Int) * 1099511627776 = (-286335314653 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P04AtanValue.lo))) = q11EdgeS003G030082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G030082P04.g.hi = N3.frac (-286335314629) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-286335314629 : Int) * 1099511627776 = (-286335314629 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P04AtanValue.hi))) = q11EdgeS003G030082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G030082P04.l.lo = N3.frac (532348021297) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (532348021297 : Int) * 1099511627776 = (532348021297 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P04LogValue.lo) = q11EdgeS003G030082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G030082P04.l.hi = N3.frac (532348021311) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (532348021311 : Int) * 1099511627776 = (532348021311 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P04LogValue.hi) = q11EdgeS003G030082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G030082P04.a.lo = N3.frac (720116401007) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (720116401007 : Int) * 549755813888 = (720116401007 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G030082P04AtanValue.lo = q11EdgeS003G030082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G030082P04.a.hi = N3.frac (45007275063) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (45007275063 : Int) * 34359738368 = (45007275063 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS003G030082P04AtanValue.hi = q11EdgeS003G030082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G030082P04_exact : edge (q11EdgeS003G030082X - pinnedEdge 4) q11EdgeS003G030082Y = q11EdgeS003G030082P04 := by
  rw [q11EdgeS003G030082P04U_exact]
  exact q11EdgeS003G030082P04AtU_exact

end Li2Lean.P0.Q11Data
end
