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
def q11EdgeS003G030082E2U : Rat := ((100493950534587481 : Rat) / 316118710728845000)
def q11EdgeS003G030082E2LogArgument : Rat := ((27611795471004617075695315466925361 : Rat) / 99931039272867182911115034025000000)
def q11EdgeS003G030082E2AtanArgument : Rat := ((100493950534587481 : Rat) / 132335790234375000)
theorem q11EdgeS003G030082E2U_exact : q11EdgeS003G030082X - 2 = q11EdgeS003G030082E2U := by
  have hBridge1 : q11EdgeS003G030082X = N3.frac (732731371992277481) (316118710728845000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((732731371992277481 : Int) * 1 - (2 : Int) * 316118710728845000) * (316118710728845000 : Int) = (100493950534587481 : Int) * 316118710728845000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G030082X - (2 : Rat)) = N3.frac (100493950534587481) (316118710728845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G030082E2U = N3.frac (100493950534587481) (316118710728845000) := rfl
  have hInt9 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (100493950534587481 : Int) * 316118710728845000 = (100493950534587481 : Int) * 316118710728845000 := rfl
  have hBridge12 : (q11EdgeS003G030082X - (2 : Rat)) = q11EdgeS003G030082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G030082E2LogArgument_exact : q11EdgeS003G030082E2U ^ 2 + q11EdgeS003G030082Y ^ 2 = q11EdgeS003G030082E2LogArgument := by
  have hBridge1 : q11EdgeS003G030082E2U = N3.frac (100493950534587481) (316118710728845000) := rfl
  have hInt2 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (100493950534587481 : Int) * (100493950534587481 : Int) * (99931039272867182911115034025000000 : Int) = (10099034094048115458263674841925361 : Int) * 316118710728845000 * 316118710728845000 := rfl
  have hBridge6 : (q11EdgeS003G030082E2U * q11EdgeS003G030082E2U) = N3.frac (10099034094048115458263674841925361) (99931039272867182911115034025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082E2U ^ 2) = (q11EdgeS003G030082E2U * q11EdgeS003G030082E2U) := pow_two q11EdgeS003G030082E2U
  have hBridge8 : (q11EdgeS003G030082E2U ^ 2) = N3.frac (10099034094048115458263674841925361) (99931039272867182911115034025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((10099034094048115458263674841925361 : Int) * 3997241570914687316444601361 + (700510455078260064697265625 : Int) * 99931039272867182911115034025000000) * (99931039272867182911115034025000000 : Int) = (27611795471004617075695315466925361 : Int) * 99931039272867182911115034025000000 * 3997241570914687316444601361 := rfl
  have hBridge21 : ((q11EdgeS003G030082E2U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = N3.frac (27611795471004617075695315466925361) (99931039272867182911115034025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G030082E2LogArgument = N3.frac (27611795471004617075695315466925361) (99931039272867182911115034025000000) := rfl
  have hInt23 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27611795471004617075695315466925361 : Int) * 99931039272867182911115034025000000 = (27611795471004617075695315466925361 : Int) * 99931039272867182911115034025000000 := rfl
  have hBridge26 : ((q11EdgeS003G030082E2U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = q11EdgeS003G030082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G030082E2AtanArgument_exact : q11EdgeS003G030082E2U / q11EdgeS003G030082Y = q11EdgeS003G030082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G030082E2U = N3.frac (100493950534587481) (316118710728845000) := rfl
  have hBridge2 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26467158046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (100493950534587481 : Int) * 63223742145769 * (132335790234375000 : Int) = (100493950534587481 : Int) * 316118710728845000 * (26467158046875 : Int) := rfl
  have hBridge8 : (q11EdgeS003G030082E2U / q11EdgeS003G030082Y) = N3.frac (100493950534587481) (132335790234375000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G030082E2AtanArgument = N3.frac (100493950534587481) (132335790234375000) := rfl
  have hInt10 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100493950534587481 : Int) * 132335790234375000 = (100493950534587481 : Int) * 132335790234375000 := rfl
  have hBridge13 : (q11EdgeS003G030082E2U / q11EdgeS003G030082Y) = q11EdgeS003G030082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G030082E2LogK : Int := -2
def q11EdgeS003G030082E2LogDown : Rat := ((1215217630279 : Rat) / 1099511627776)
def q11EdgeS003G030082E2LogUp : Rat := ((151902203785 : Rat) / 137438953472)
def q11EdgeS003G030082E2LogY : Rat := ((115706002503 : Rat) / 2314729258055)
theorem q11EdgeS003G030082E2LogK_exact : logRed q11EdgeS003G030082E2LogArgument = q11EdgeS003G030082E2LogK := by
  have hBridge1 : q11EdgeS003G030082E2LogArgument = N3.frac (27611795471004617075695315466925361) (99931039272867182911115034025000000) := rfl
  have hInt2 : (99931039272867182911115034025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12966304281096494716560344112108241 : Int) * 27611795471004617075695315466925361 + (-3582700074266681983126969434130236 : Int) * 99931039272867182911115034025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G030082E2LogArgument.num = (27611795471004617075695315466925361 : Int) ∧ q11EdgeS003G030082E2LogArgument.den = (99931039272867182911115034025000000 : Nat) := N3.canonical hInt2 (12966304281096494716560344112108241) (-3582700074266681983126969434130236) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 114 ≤ 27611795471004617075695315466925361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (27611795471004617075695315466925361 : Nat) < 2 ^ (114 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 27611795471004617075695315466925361 = 114 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 116 ≤ 99931039272867182911115034025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99931039272867182911115034025000000 : Nat) < 2 ^ (116 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99931039272867182911115034025000000 = 116 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24982759818216795727778758506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27611795471004617075695315466925361 : Int) * 4 * (24982759818216795727778758506250000 : Int) = (27611795471004617075695315466925361 : Int) * 99931039272867182911115034025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G030082E2LogArgument / pow2z (-2 : Int)) = N3.frac (27611795471004617075695315466925361) (24982759818216795727778758506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (24982759818216795727778758506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24982759818216795727778758506249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (27611795471004617075695315466925361 : Int) * 3 ≤ (4 : Int) * 24982759818216795727778758506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17095652859853331684029087624223917 rfl
  have hBridge43 : (q11EdgeS003G030082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (24982759818216795727778758506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24982759818216795727778758506249999 rfl
  have hInt46 : (2 : Int) * 24982759818216795727778758506250000 ≤ (27611795471004617075695315466925361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32869866776580259771528429388276083 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G030082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (114 : Int) - 116 = -2 := rfl
  have he : (Nat.log2 q11EdgeS003G030082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G030082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 27611795471004617075695315466925361 : Int) - (Nat.log2 99931039272867182911115034025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS003G030082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS003G030082E2LogDown_exact : rdn (q11EdgeS003G030082E2LogArgument / pow2z q11EdgeS003G030082E2LogK) = q11EdgeS003G030082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G030082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G030082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G030082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G030082E2LogArgument = N3.frac (27611795471004617075695315466925361) (99931039272867182911115034025000000) := rfl
  have hInt11 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24982759818216795727778758506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (27611795471004617075695315466925361 : Int) * 4 * (24982759818216795727778758506250000 : Int) = (27611795471004617075695315466925361 : Int) * 99931039272867182911115034025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G030082E2LogArgument / pow2z q11EdgeS003G030082E2LogK) = N3.frac (27611795471004617075695315466925361) (24982759818216795727778758506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (24982759818216795727778758506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1215217630279 : Int) * 24982759818216795727778758506250000 ≤ (27611795471004617075695315466925361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19435811121407231699194352262677136 rfl
  have hInt19 : (27611795471004617075695315466925361 : Int) * 1099511627776 < ((1215217630279 : Int)+1) * 24982759818216795727778758506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5546948696809564028584406243572863 rfl
  have hBridge20 : (rdn (q11EdgeS003G030082E2LogArgument / pow2z q11EdgeS003G030082E2LogK)) = N3.frac (1215217630279) 1099511627776 := root129_rdn_cert (1215217630279 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G030082E2LogDown = N3.frac (1215217630279) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1215217630279 : Int) * 1099511627776 = (1215217630279 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G030082E2LogArgument / pow2z q11EdgeS003G030082E2LogK)) = q11EdgeS003G030082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G030082E2LogUp_exact : rup (q11EdgeS003G030082E2LogArgument / pow2z q11EdgeS003G030082E2LogK) = q11EdgeS003G030082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS003G030082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G030082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G030082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G030082E2LogArgument = N3.frac (27611795471004617075695315466925361) (99931039272867182911115034025000000) := rfl
  have hInt18 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24982759818216795727778758506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27611795471004617075695315466925361 : Int) * 4 * (24982759818216795727778758506250000 : Int) = (27611795471004617075695315466925361 : Int) * 99931039272867182911115034025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G030082E2LogArgument / pow2z q11EdgeS003G030082E2LogK) = N3.frac (27611795471004617075695315466925361) (24982759818216795727778758506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (24982759818216795727778758506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1215217630280 : Int)-1) * 24982759818216795727778758506250000 < (27611795471004617075695315466925361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19435811121407231699194352262677135 rfl
  have hInt26 : (27611795471004617075695315466925361 : Int) * 1099511627776 ≤ (1215217630280 : Int) * 24982759818216795727778758506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5546948696809564028584406243572864 rfl
  have hBridge27 : (rup (q11EdgeS003G030082E2LogArgument / pow2z q11EdgeS003G030082E2LogK)) = N3.frac (1215217630280) 1099511627776 := root129_rup_cert (1215217630280 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G030082E2LogUp = N3.frac (151902203785) (137438953472) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1215217630280 : Int) * 137438953472 = (151902203785 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G030082E2LogArgument / pow2z q11EdgeS003G030082E2LogK)) = q11EdgeS003G030082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G030082E2LogY_exact : logCoordinate q11EdgeS003G030082E2LogDown = q11EdgeS003G030082E2LogY := by
  have hBridge1 : q11EdgeS003G030082E2LogDown = N3.frac (1215217630279) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1215217630279 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (115706002503 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G030082E2LogDown - (1 : Rat)) = N3.frac (115706002503) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1215217630279 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2314729258055 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G030082E2LogDown + (1 : Rat)) = N3.frac (2314729258055) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (115706002503 : Int) * 1099511627776 * (2314729258055 : Int) = (115706002503 : Int) * 1099511627776 * (2314729258055 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G030082E2LogDown - (1 : Rat)) / (q11EdgeS003G030082E2LogDown + (1 : Rat))) = N3.frac (115706002503) (2314729258055) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G030082E2LogDown = ((q11EdgeS003G030082E2LogDown - (1 : Rat)) / (q11EdgeS003G030082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G030082E2LogDown = N3.frac (115706002503) (2314729258055) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G030082E2LogY = N3.frac (115706002503) (2314729258055) := rfl
  have hInt23 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (115706002503 : Int) * 2314729258055 = (115706002503 : Int) * 2314729258055 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G030082E2LogDown = q11EdgeS003G030082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G030082E2LogH0 : Rat := ((48613491104162553679388945367182261907008749118298402406433550567198449316434494170061477984613134940475796698251314361331524 : Rat) / 48572974168438945800923473129157072663419112099152649984217444282196631660110396425785985974536021489213659254755728623046875)
def q11EdgeS003G030082E2LogH1 : Rat := ((9079168330741574312436617265554550716526106054606894633530183295708723109677472113490168999495539883 : Rat) / 27196658561777902524091387208595564505322042032153675275343084283832291899176503106716346528700390625)
def q11EdgeS003G030082E2LogH2 : Rat := ((339000096035220755442299944747033799806366266049091822343246479786945372704 : Rat) / 1691974806037834984688074494193633855224823458142279460432996363062074546875)
def q11EdgeS003G030082E2LogH3 : Rat := ((316401409719891987239301486224838747516642619665367 : Rat) / 2210505143234481706829812511389962027208731227598125)
def q11EdgeS003G030082E2LogH4 : Rat := ((59058177830191376786598356 : Rat) / 530439182271489227455919475)
def q11EdgeS003G030082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082E2LogP1 : Rat := ((13387879015224242265009 : Rat) / 5357971538095850782383025)
def q11EdgeS003G030082E2LogP2 : Rat := ((179235304526281626853030404365686366585770081 : Rat) / 28707859003045216971815746901168338015697808150625)
def q11EdgeS003G030082E2LogP3 : Rat := ((2399580572254732438782297501538481787915733137796854792031945395729 : Rat) / 153815891457984998608006772199421259565893041649298132766636033005643140625)
def q11EdgeS003G030082E2LogP4 : Rat := ((32125294388628911034207286458525779368994595082147935567293036399787668807957879794746561 : Rat) / 824141168538724318911860218442289833494607334307687129555851038904008845429591003233828682687890625)
def q11EdgeS003G030082E2LogP5 : Rat := ((430089554603426101434952742442482744044954196053430898495234227864771663510950833608144405264360739857753384049 : Rat) / 4415724924403540527356679375377915696674464736286604544019767662017875605464581493253271452230547408110332659523248056640625)
def q11EdgeS003G030082E2LogP6 : Rat := ((5757986922742349206385249459799738961545237035409961480157621390204542104733279507543529628531917657917522091085000475044282411441441 : Rat) / 23659328465014622460798901749751986518089260191218751361642614919749806000639641491439467879653324746022740664783461685481183884854126286113525390625)
theorem q11EdgeS003G030082E2LogH6_exact : hsum (q11EdgeS003G030082E2LogY ^ 2) 6 0 = q11EdgeS003G030082E2LogH6 := by
  have hBridge1 : q11EdgeS003G030082E2LogY = N3.frac (115706002503) (2314729258055) := rfl
  have hInt2 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115706002503 : Int) * (115706002503 : Int) * (5357971538095850782383025 : Int) = (13387879015224242265009 : Int) * 2314729258055 * 2314729258055 := rfl
  have hBridge6 : (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogY) = N3.frac (13387879015224242265009) (5357971538095850782383025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082E2LogY ^ 2) = (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogY) := pow_two q11EdgeS003G030082E2LogY
  have hBridge8 : (q11EdgeS003G030082E2LogY ^ 2) = N3.frac (13387879015224242265009) (5357971538095850782383025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G030082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G030082E2LogH5_exact : hsum (q11EdgeS003G030082E2LogY ^ 2) 5 1 = q11EdgeS003G030082E2LogH5 := by
  have hBridge1 : q11EdgeS003G030082E2LogY = N3.frac (115706002503) (2314729258055) := rfl
  have hInt2 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115706002503 : Int) * (115706002503 : Int) * (5357971538095850782383025 : Int) = (13387879015224242265009 : Int) * 2314729258055 * 2314729258055 := rfl
  have hBridge6 : (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogY) = N3.frac (13387879015224242265009) (5357971538095850782383025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082E2LogY ^ 2) = (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogY) := pow_two q11EdgeS003G030082E2LogY
  have hBridge8 : (q11EdgeS003G030082E2LogY ^ 2) = N3.frac (13387879015224242265009) (5357971538095850782383025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13387879015224242265009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5357971538095850782383025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G030082E2LogY ^ 2) * q11EdgeS003G030082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082E2LogY ^ 2) * q11EdgeS003G030082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082E2LogY ^ 2) * q11EdgeS003G030082E2LogH6)) = q11EdgeS003G030082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082E2LogY ^ 2) 5 0 q11EdgeS003G030082E2LogH6 q11EdgeS003G030082E2LogH5 q11EdgeS003G030082E2LogH6_exact hBridge32
theorem q11EdgeS003G030082E2LogH4_exact : hsum (q11EdgeS003G030082E2LogY ^ 2) 4 2 = q11EdgeS003G030082E2LogH4 := by
  have hBridge1 : q11EdgeS003G030082E2LogY = N3.frac (115706002503) (2314729258055) := rfl
  have hInt2 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115706002503 : Int) * (115706002503 : Int) * (5357971538095850782383025 : Int) = (13387879015224242265009 : Int) * 2314729258055 * 2314729258055 := rfl
  have hBridge6 : (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogY) = N3.frac (13387879015224242265009) (5357971538095850782383025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082E2LogY ^ 2) = (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogY) := pow_two q11EdgeS003G030082E2LogY
  have hBridge8 : (q11EdgeS003G030082E2LogY ^ 2) = N3.frac (13387879015224242265009) (5357971538095850782383025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082E2LogH4 = N3.frac (59058177830191376786598356) (530439182271489227455919475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58937686919054358606213275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13387879015224242265009 : Int) * (1 : Int) * (58937686919054358606213275 : Int) = (13387879015224242265009 : Int) * 5357971538095850782383025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G030082E2LogY ^ 2) * q11EdgeS003G030082E2LogH5) = N3.frac (13387879015224242265009) (58937686919054358606213275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58937686919054358606213275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (530439182271489227455919475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58937686919054358606213275 + (13387879015224242265009 : Int) * 9) * (530439182271489227455919475 : Int) = (59058177830191376786598356 : Int) * 9 * 58937686919054358606213275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082E2LogY ^ 2) * q11EdgeS003G030082E2LogH5)) = N3.frac (59058177830191376786598356) (530439182271489227455919475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (530439182271489227455919475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (530439182271489227455919475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59058177830191376786598356 : Int) * 530439182271489227455919475 = (59058177830191376786598356 : Int) * 530439182271489227455919475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082E2LogY ^ 2) * q11EdgeS003G030082E2LogH5)) = q11EdgeS003G030082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082E2LogY ^ 2) 4 1 q11EdgeS003G030082E2LogH5 q11EdgeS003G030082E2LogH4 q11EdgeS003G030082E2LogH5_exact hBridge32
theorem q11EdgeS003G030082E2LogH3_exact : hsum (q11EdgeS003G030082E2LogY ^ 2) 3 3 = q11EdgeS003G030082E2LogH3 := by
  have hBridge1 : q11EdgeS003G030082E2LogY = N3.frac (115706002503) (2314729258055) := rfl
  have hInt2 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115706002503 : Int) * (115706002503 : Int) * (5357971538095850782383025 : Int) = (13387879015224242265009 : Int) * 2314729258055 * 2314729258055 := rfl
  have hBridge6 : (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogY) = N3.frac (13387879015224242265009) (5357971538095850782383025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082E2LogY ^ 2) = (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogY) := pow_two q11EdgeS003G030082E2LogY
  have hBridge8 : (q11EdgeS003G030082E2LogY ^ 2) = N3.frac (13387879015224242265009) (5357971538095850782383025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082E2LogH3 = N3.frac (316401409719891987239301486224838747516642619665367) (2210505143234481706829812511389962027208731227598125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082E2LogH4 = N3.frac (59058177830191376786598356) (530439182271489227455919475) := rfl
  have hInt19 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (530439182271489227455919475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (315786449033497386689973215912851718172675889656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13387879015224242265009 : Int) * (59058177830191376786598356 : Int) * (315786449033497386689973215912851718172675889656875 : Int) = (87851526627800078475467187426718477709532858356 : Int) * 5357971538095850782383025 * 530439182271489227455919475 := rfl
  have hBridge23 : ((q11EdgeS003G030082E2LogY ^ 2) * q11EdgeS003G030082E2LogH4) = N3.frac (87851526627800078475467187426718477709532858356) (315786449033497386689973215912851718172675889656875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (315786449033497386689973215912851718172675889656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2210505143234481706829812511389962027208731227598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 315786449033497386689973215912851718172675889656875 + (87851526627800078475467187426718477709532858356 : Int) * 7) * (2210505143234481706829812511389962027208731227598125 : Int) = (316401409719891987239301486224838747516642619665367 : Int) * 7 * 315786449033497386689973215912851718172675889656875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082E2LogY ^ 2) * q11EdgeS003G030082E2LogH4)) = N3.frac (316401409719891987239301486224838747516642619665367) (2210505143234481706829812511389962027208731227598125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2210505143234481706829812511389962027208731227598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2210505143234481706829812511389962027208731227598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (316401409719891987239301486224838747516642619665367 : Int) * 2210505143234481706829812511389962027208731227598125 = (316401409719891987239301486224838747516642619665367 : Int) * 2210505143234481706829812511389962027208731227598125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082E2LogY ^ 2) * q11EdgeS003G030082E2LogH4)) = q11EdgeS003G030082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082E2LogY ^ 2) 3 2 q11EdgeS003G030082E2LogH4 q11EdgeS003G030082E2LogH3 q11EdgeS003G030082E2LogH4_exact hBridge32
theorem q11EdgeS003G030082E2LogH2_exact : hsum (q11EdgeS003G030082E2LogY ^ 2) 2 4 = q11EdgeS003G030082E2LogH2 := by
  have hBridge1 : q11EdgeS003G030082E2LogY = N3.frac (115706002503) (2314729258055) := rfl
  have hInt2 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115706002503 : Int) * (115706002503 : Int) * (5357971538095850782383025 : Int) = (13387879015224242265009 : Int) * 2314729258055 * 2314729258055 := rfl
  have hBridge6 : (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogY) = N3.frac (13387879015224242265009) (5357971538095850782383025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082E2LogY ^ 2) = (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogY) := pow_two q11EdgeS003G030082E2LogY
  have hBridge8 : (q11EdgeS003G030082E2LogY ^ 2) = N3.frac (13387879015224242265009) (5357971538095850782383025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082E2LogH2 = N3.frac (339000096035220755442299944747033799806366266049091822343246479786945372704) (1691974806037834984688074494193633855224823458142279460432996363062074546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082E2LogH3 = N3.frac (316401409719891987239301486224838747516642619665367) (2210505143234481706829812511389962027208731227598125) := rfl
  have hInt19 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2210505143234481706829812511389962027208731227598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1691974806037834984688074494193633855224823458142279460432996363062074546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13387879015224242265009 : Int) * (316401409719891987239301486224838747516642619665367 : Int) * (1691974806037834984688074494193633855224823458142279460432996363062074546875 : Int) = (605134827653758504685045908307028761401574420635930256647207174530463329 : Int) * 5357971538095850782383025 * 2210505143234481706829812511389962027208731227598125 := rfl
  have hBridge23 : ((q11EdgeS003G030082E2LogY ^ 2) * q11EdgeS003G030082E2LogH3) = N3.frac (605134827653758504685045908307028761401574420635930256647207174530463329) (1691974806037834984688074494193633855224823458142279460432996363062074546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1691974806037834984688074494193633855224823458142279460432996363062074546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1691974806037834984688074494193633855224823458142279460432996363062074546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1691974806037834984688074494193633855224823458142279460432996363062074546875 + (605134827653758504685045908307028761401574420635930256647207174530463329 : Int) * 5) * (1691974806037834984688074494193633855224823458142279460432996363062074546875 : Int) = (339000096035220755442299944747033799806366266049091822343246479786945372704 : Int) * 5 * 1691974806037834984688074494193633855224823458142279460432996363062074546875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082E2LogY ^ 2) * q11EdgeS003G030082E2LogH3)) = N3.frac (339000096035220755442299944747033799806366266049091822343246479786945372704) (1691974806037834984688074494193633855224823458142279460432996363062074546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1691974806037834984688074494193633855224823458142279460432996363062074546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1691974806037834984688074494193633855224823458142279460432996363062074546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (339000096035220755442299944747033799806366266049091822343246479786945372704 : Int) * 1691974806037834984688074494193633855224823458142279460432996363062074546875 = (339000096035220755442299944747033799806366266049091822343246479786945372704 : Int) * 1691974806037834984688074494193633855224823458142279460432996363062074546875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082E2LogY ^ 2) * q11EdgeS003G030082E2LogH3)) = q11EdgeS003G030082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082E2LogY ^ 2) 2 3 q11EdgeS003G030082E2LogH3 q11EdgeS003G030082E2LogH2 q11EdgeS003G030082E2LogH3_exact hBridge32
theorem q11EdgeS003G030082E2LogH1_exact : hsum (q11EdgeS003G030082E2LogY ^ 2) 1 5 = q11EdgeS003G030082E2LogH1 := by
  have hBridge1 : q11EdgeS003G030082E2LogY = N3.frac (115706002503) (2314729258055) := rfl
  have hInt2 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115706002503 : Int) * (115706002503 : Int) * (5357971538095850782383025 : Int) = (13387879015224242265009 : Int) * 2314729258055 * 2314729258055 := rfl
  have hBridge6 : (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogY) = N3.frac (13387879015224242265009) (5357971538095850782383025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082E2LogY ^ 2) = (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogY) := pow_two q11EdgeS003G030082E2LogY
  have hBridge8 : (q11EdgeS003G030082E2LogY ^ 2) = N3.frac (13387879015224242265009) (5357971538095850782383025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082E2LogH1 = N3.frac (9079168330741574312436617265554550716526106054606894633530183295708723109677472113490168999495539883) (27196658561777902524091387208595564505322042032153675275343084283832291899176503106716346528700390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082E2LogH2 = N3.frac (339000096035220755442299944747033799806366266049091822343246479786945372704) (1691974806037834984688074494193633855224823458142279460432996363062074546875) := rfl
  have hInt19 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1691974806037834984688074494193633855224823458142279460432996363062074546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9065552853925967508030462402865188168440680677384558425114361427944097299725501035572115509566796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13387879015224242265009 : Int) * (339000096035220755442299944747033799806366266049091822343246479786945372704 : Int) * (9065552853925967508030462402865188168440680677384558425114361427944097299725501035572115509566796875 : Int) = (4538492271868934802051620896454182695141792407445402805273955921541936650657025972684496642914336 : Int) * 5357971538095850782383025 * 1691974806037834984688074494193633855224823458142279460432996363062074546875 := rfl
  have hBridge23 : ((q11EdgeS003G030082E2LogY ^ 2) * q11EdgeS003G030082E2LogH2) = N3.frac (4538492271868934802051620896454182695141792407445402805273955921541936650657025972684496642914336) (9065552853925967508030462402865188168440680677384558425114361427944097299725501035572115509566796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9065552853925967508030462402865188168440680677384558425114361427944097299725501035572115509566796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27196658561777902524091387208595564505322042032153675275343084283832291899176503106716346528700390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9065552853925967508030462402865188168440680677384558425114361427944097299725501035572115509566796875 + (4538492271868934802051620896454182695141792407445402805273955921541936650657025972684496642914336 : Int) * 3) * (27196658561777902524091387208595564505322042032153675275343084283832291899176503106716346528700390625 : Int) = (9079168330741574312436617265554550716526106054606894633530183295708723109677472113490168999495539883 : Int) * 3 * 9065552853925967508030462402865188168440680677384558425114361427944097299725501035572115509566796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082E2LogY ^ 2) * q11EdgeS003G030082E2LogH2)) = N3.frac (9079168330741574312436617265554550716526106054606894633530183295708723109677472113490168999495539883) (27196658561777902524091387208595564505322042032153675275343084283832291899176503106716346528700390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27196658561777902524091387208595564505322042032153675275343084283832291899176503106716346528700390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27196658561777902524091387208595564505322042032153675275343084283832291899176503106716346528700390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9079168330741574312436617265554550716526106054606894633530183295708723109677472113490168999495539883 : Int) * 27196658561777902524091387208595564505322042032153675275343084283832291899176503106716346528700390625 = (9079168330741574312436617265554550716526106054606894633530183295708723109677472113490168999495539883 : Int) * 27196658561777902524091387208595564505322042032153675275343084283832291899176503106716346528700390625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082E2LogY ^ 2) * q11EdgeS003G030082E2LogH2)) = q11EdgeS003G030082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082E2LogY ^ 2) 1 4 q11EdgeS003G030082E2LogH2 q11EdgeS003G030082E2LogH1 q11EdgeS003G030082E2LogH2_exact hBridge32
theorem q11EdgeS003G030082E2LogH0_exact : hsum (q11EdgeS003G030082E2LogY ^ 2) 0 6 = q11EdgeS003G030082E2LogH0 := by
  have hBridge1 : q11EdgeS003G030082E2LogY = N3.frac (115706002503) (2314729258055) := rfl
  have hInt2 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115706002503 : Int) * (115706002503 : Int) * (5357971538095850782383025 : Int) = (13387879015224242265009 : Int) * 2314729258055 * 2314729258055 := rfl
  have hBridge6 : (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogY) = N3.frac (13387879015224242265009) (5357971538095850782383025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082E2LogY ^ 2) = (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogY) := pow_two q11EdgeS003G030082E2LogY
  have hBridge8 : (q11EdgeS003G030082E2LogY ^ 2) = N3.frac (13387879015224242265009) (5357971538095850782383025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082E2LogH0 = N3.frac (48613491104162553679388945367182261907008749118298402406433550567198449316434494170061477984613134940475796698251314361331524) (48572974168438945800923473129157072663419112099152649984217444282196631660110396425785985974536021489213659254755728623046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082E2LogH1 = N3.frac (9079168330741574312436617265554550716526106054606894633530183295708723109677472113490168999495539883) (27196658561777902524091387208595564505322042032153675275343084283832291899176503106716346528700390625) := rfl
  have hInt19 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27196658561777902524091387208595564505322042032153675275343084283832291899176503106716346528700390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48572974168438945800923473129157072663419112099152649984217444282196631660110396425785985974536021489213659254755728623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13387879015224242265009 : Int) * (9079168330741574312436617265554550716526106054606894633530183295708723109677472113490168999495539883 : Int) * (48572974168438945800923473129157072663419112099152649984217444282196631660110396425785985974536021489213659254755728623046875 : Int) = (40516935723607878465472238025189243589637019145752422216106285001817656324097744275492010077113451262137443495585738284649 : Int) * 5357971538095850782383025 * 27196658561777902524091387208595564505322042032153675275343084283832291899176503106716346528700390625 := rfl
  have hBridge23 : ((q11EdgeS003G030082E2LogY ^ 2) * q11EdgeS003G030082E2LogH1) = N3.frac (40516935723607878465472238025189243589637019145752422216106285001817656324097744275492010077113451262137443495585738284649) (48572974168438945800923473129157072663419112099152649984217444282196631660110396425785985974536021489213659254755728623046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48572974168438945800923473129157072663419112099152649984217444282196631660110396425785985974536021489213659254755728623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48572974168438945800923473129157072663419112099152649984217444282196631660110396425785985974536021489213659254755728623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48572974168438945800923473129157072663419112099152649984217444282196631660110396425785985974536021489213659254755728623046875 + (40516935723607878465472238025189243589637019145752422216106285001817656324097744275492010077113451262137443495585738284649 : Int) * 1) * (48572974168438945800923473129157072663419112099152649984217444282196631660110396425785985974536021489213659254755728623046875 : Int) = (48613491104162553679388945367182261907008749118298402406433550567198449316434494170061477984613134940475796698251314361331524 : Int) * 1 * 48572974168438945800923473129157072663419112099152649984217444282196631660110396425785985974536021489213659254755728623046875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082E2LogY ^ 2) * q11EdgeS003G030082E2LogH1)) = N3.frac (48613491104162553679388945367182261907008749118298402406433550567198449316434494170061477984613134940475796698251314361331524) (48572974168438945800923473129157072663419112099152649984217444282196631660110396425785985974536021489213659254755728623046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48572974168438945800923473129157072663419112099152649984217444282196631660110396425785985974536021489213659254755728623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48572974168438945800923473129157072663419112099152649984217444282196631660110396425785985974536021489213659254755728623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48613491104162553679388945367182261907008749118298402406433550567198449316434494170061477984613134940475796698251314361331524 : Int) * 48572974168438945800923473129157072663419112099152649984217444282196631660110396425785985974536021489213659254755728623046875 = (48613491104162553679388945367182261907008749118298402406433550567198449316434494170061477984613134940475796698251314361331524 : Int) * 48572974168438945800923473129157072663419112099152649984217444282196631660110396425785985974536021489213659254755728623046875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082E2LogY ^ 2) * q11EdgeS003G030082E2LogH1)) = q11EdgeS003G030082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082E2LogY ^ 2) 0 5 q11EdgeS003G030082E2LogH1 q11EdgeS003G030082E2LogH0 q11EdgeS003G030082E2LogH1_exact hBridge32
theorem q11EdgeS003G030082E2LogP0_exact : (q11EdgeS003G030082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G030082E2LogP0 := by
  have hBridge1 : q11EdgeS003G030082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G030082E2LogP1_exact : (q11EdgeS003G030082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G030082E2LogP1 := by
  have hBridge1 : q11EdgeS003G030082E2LogP1 = N3.frac (13387879015224242265009) (5357971538095850782383025) := rfl
  have hBridge2 : q11EdgeS003G030082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082E2LogY = N3.frac (115706002503) (2314729258055) := rfl
  have hInt4 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (115706002503 : Int) * (115706002503 : Int) * (5357971538095850782383025 : Int) = (13387879015224242265009 : Int) * 2314729258055 * 2314729258055 := rfl
  have hBridge8 : (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogY) = N3.frac (13387879015224242265009) (5357971538095850782383025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082E2LogY ^ 2) = (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogY) := pow_two q11EdgeS003G030082E2LogY
  have hBridge10 : (q11EdgeS003G030082E2LogY ^ 2) = N3.frac (13387879015224242265009) (5357971538095850782383025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13387879015224242265009 : Int) * (5357971538095850782383025 : Int) = (13387879015224242265009 : Int) * 1 * 5357971538095850782383025 := rfl
  have hBridge15 : (q11EdgeS003G030082E2LogP0 * (q11EdgeS003G030082E2LogY ^ 2)) = N3.frac (13387879015224242265009) (5357971538095850782383025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13387879015224242265009 : Int) * 5357971538095850782383025 = (13387879015224242265009 : Int) * 5357971538095850782383025 := rfl
  have hBridge19 : (q11EdgeS003G030082E2LogP0 * (q11EdgeS003G030082E2LogY ^ 2)) = q11EdgeS003G030082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082E2LogY ^ 2) 0 q11EdgeS003G030082E2LogP0 q11EdgeS003G030082E2LogP1 q11EdgeS003G030082E2LogP0_exact hBridge19
theorem q11EdgeS003G030082E2LogP2_exact : (q11EdgeS003G030082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G030082E2LogP2 := by
  have hBridge1 : q11EdgeS003G030082E2LogP2 = N3.frac (179235304526281626853030404365686366585770081) (28707859003045216971815746901168338015697808150625) := rfl
  have hBridge2 : q11EdgeS003G030082E2LogP1 = N3.frac (13387879015224242265009) (5357971538095850782383025) := rfl
  have hBridge3 : q11EdgeS003G030082E2LogY = N3.frac (115706002503) (2314729258055) := rfl
  have hInt4 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (115706002503 : Int) * (115706002503 : Int) * (5357971538095850782383025 : Int) = (13387879015224242265009 : Int) * 2314729258055 * 2314729258055 := rfl
  have hBridge8 : (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogY) = N3.frac (13387879015224242265009) (5357971538095850782383025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082E2LogY ^ 2) = (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogY) := pow_two q11EdgeS003G030082E2LogY
  have hBridge10 : (q11EdgeS003G030082E2LogY ^ 2) = N3.frac (13387879015224242265009) (5357971538095850782383025) := hBridge9.trans hBridge8
  have hInt11 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28707859003045216971815746901168338015697808150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13387879015224242265009 : Int) * (13387879015224242265009 : Int) * (28707859003045216971815746901168338015697808150625 : Int) = (179235304526281626853030404365686366585770081 : Int) * 5357971538095850782383025 * 5357971538095850782383025 := rfl
  have hBridge15 : (q11EdgeS003G030082E2LogP1 * (q11EdgeS003G030082E2LogY ^ 2)) = N3.frac (179235304526281626853030404365686366585770081) (28707859003045216971815746901168338015697808150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28707859003045216971815746901168338015697808150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28707859003045216971815746901168338015697808150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (179235304526281626853030404365686366585770081 : Int) * 28707859003045216971815746901168338015697808150625 = (179235304526281626853030404365686366585770081 : Int) * 28707859003045216971815746901168338015697808150625 := rfl
  have hBridge19 : (q11EdgeS003G030082E2LogP1 * (q11EdgeS003G030082E2LogY ^ 2)) = q11EdgeS003G030082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082E2LogY ^ 2) 1 q11EdgeS003G030082E2LogP1 q11EdgeS003G030082E2LogP2 q11EdgeS003G030082E2LogP1_exact hBridge19
theorem q11EdgeS003G030082E2LogP3_exact : (q11EdgeS003G030082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G030082E2LogP3 := by
  have hBridge1 : q11EdgeS003G030082E2LogP3 = N3.frac (2399580572254732438782297501538481787915733137796854792031945395729) (153815891457984998608006772199421259565893041649298132766636033005643140625) := rfl
  have hBridge2 : q11EdgeS003G030082E2LogP2 = N3.frac (179235304526281626853030404365686366585770081) (28707859003045216971815746901168338015697808150625) := rfl
  have hBridge3 : q11EdgeS003G030082E2LogY = N3.frac (115706002503) (2314729258055) := rfl
  have hInt4 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (115706002503 : Int) * (115706002503 : Int) * (5357971538095850782383025 : Int) = (13387879015224242265009 : Int) * 2314729258055 * 2314729258055 := rfl
  have hBridge8 : (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogY) = N3.frac (13387879015224242265009) (5357971538095850782383025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082E2LogY ^ 2) = (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogY) := pow_two q11EdgeS003G030082E2LogY
  have hBridge10 : (q11EdgeS003G030082E2LogY ^ 2) = N3.frac (13387879015224242265009) (5357971538095850782383025) := hBridge9.trans hBridge8
  have hInt11 : (28707859003045216971815746901168338015697808150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (153815891457984998608006772199421259565893041649298132766636033005643140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (179235304526281626853030404365686366585770081 : Int) * (13387879015224242265009 : Int) * (153815891457984998608006772199421259565893041649298132766636033005643140625 : Int) = (2399580572254732438782297501538481787915733137796854792031945395729 : Int) * 28707859003045216971815746901168338015697808150625 * 5357971538095850782383025 := rfl
  have hBridge15 : (q11EdgeS003G030082E2LogP2 * (q11EdgeS003G030082E2LogY ^ 2)) = N3.frac (2399580572254732438782297501538481787915733137796854792031945395729) (153815891457984998608006772199421259565893041649298132766636033005643140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (153815891457984998608006772199421259565893041649298132766636033005643140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (153815891457984998608006772199421259565893041649298132766636033005643140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2399580572254732438782297501538481787915733137796854792031945395729 : Int) * 153815891457984998608006772199421259565893041649298132766636033005643140625 = (2399580572254732438782297501538481787915733137796854792031945395729 : Int) * 153815891457984998608006772199421259565893041649298132766636033005643140625 := rfl
  have hBridge19 : (q11EdgeS003G030082E2LogP2 * (q11EdgeS003G030082E2LogY ^ 2)) = q11EdgeS003G030082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082E2LogY ^ 2) 2 q11EdgeS003G030082E2LogP2 q11EdgeS003G030082E2LogP3 q11EdgeS003G030082E2LogP2_exact hBridge19
theorem q11EdgeS003G030082E2LogP4_exact : (q11EdgeS003G030082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G030082E2LogP4 := by
  have hBridge1 : q11EdgeS003G030082E2LogP4 = N3.frac (32125294388628911034207286458525779368994595082147935567293036399787668807957879794746561) (824141168538724318911860218442289833494607334307687129555851038904008845429591003233828682687890625) := rfl
  have hBridge2 : q11EdgeS003G030082E2LogP3 = N3.frac (2399580572254732438782297501538481787915733137796854792031945395729) (153815891457984998608006772199421259565893041649298132766636033005643140625) := rfl
  have hBridge3 : q11EdgeS003G030082E2LogY = N3.frac (115706002503) (2314729258055) := rfl
  have hInt4 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (115706002503 : Int) * (115706002503 : Int) * (5357971538095850782383025 : Int) = (13387879015224242265009 : Int) * 2314729258055 * 2314729258055 := rfl
  have hBridge8 : (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogY) = N3.frac (13387879015224242265009) (5357971538095850782383025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082E2LogY ^ 2) = (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogY) := pow_two q11EdgeS003G030082E2LogY
  have hBridge10 : (q11EdgeS003G030082E2LogY ^ 2) = N3.frac (13387879015224242265009) (5357971538095850782383025) := hBridge9.trans hBridge8
  have hInt11 : (153815891457984998608006772199421259565893041649298132766636033005643140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (824141168538724318911860218442289833494607334307687129555851038904008845429591003233828682687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2399580572254732438782297501538481787915733137796854792031945395729 : Int) * (13387879015224242265009 : Int) * (824141168538724318911860218442289833494607334307687129555851038904008845429591003233828682687890625 : Int) = (32125294388628911034207286458525779368994595082147935567293036399787668807957879794746561 : Int) * 153815891457984998608006772199421259565893041649298132766636033005643140625 * 5357971538095850782383025 := rfl
  have hBridge15 : (q11EdgeS003G030082E2LogP3 * (q11EdgeS003G030082E2LogY ^ 2)) = N3.frac (32125294388628911034207286458525779368994595082147935567293036399787668807957879794746561) (824141168538724318911860218442289833494607334307687129555851038904008845429591003233828682687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (824141168538724318911860218442289833494607334307687129555851038904008845429591003233828682687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (824141168538724318911860218442289833494607334307687129555851038904008845429591003233828682687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32125294388628911034207286458525779368994595082147935567293036399787668807957879794746561 : Int) * 824141168538724318911860218442289833494607334307687129555851038904008845429591003233828682687890625 = (32125294388628911034207286458525779368994595082147935567293036399787668807957879794746561 : Int) * 824141168538724318911860218442289833494607334307687129555851038904008845429591003233828682687890625 := rfl
  have hBridge19 : (q11EdgeS003G030082E2LogP3 * (q11EdgeS003G030082E2LogY ^ 2)) = q11EdgeS003G030082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082E2LogY ^ 2) 3 q11EdgeS003G030082E2LogP3 q11EdgeS003G030082E2LogP4 q11EdgeS003G030082E2LogP3_exact hBridge19
theorem q11EdgeS003G030082E2LogP5_exact : (q11EdgeS003G030082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G030082E2LogP5 := by
  have hBridge1 : q11EdgeS003G030082E2LogP5 = N3.frac (430089554603426101434952742442482744044954196053430898495234227864771663510950833608144405264360739857753384049) (4415724924403540527356679375377915696674464736286604544019767662017875605464581493253271452230547408110332659523248056640625) := rfl
  have hBridge2 : q11EdgeS003G030082E2LogP4 = N3.frac (32125294388628911034207286458525779368994595082147935567293036399787668807957879794746561) (824141168538724318911860218442289833494607334307687129555851038904008845429591003233828682687890625) := rfl
  have hBridge3 : q11EdgeS003G030082E2LogY = N3.frac (115706002503) (2314729258055) := rfl
  have hInt4 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (115706002503 : Int) * (115706002503 : Int) * (5357971538095850782383025 : Int) = (13387879015224242265009 : Int) * 2314729258055 * 2314729258055 := rfl
  have hBridge8 : (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogY) = N3.frac (13387879015224242265009) (5357971538095850782383025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082E2LogY ^ 2) = (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogY) := pow_two q11EdgeS003G030082E2LogY
  have hBridge10 : (q11EdgeS003G030082E2LogY ^ 2) = N3.frac (13387879015224242265009) (5357971538095850782383025) := hBridge9.trans hBridge8
  have hInt11 : (824141168538724318911860218442289833494607334307687129555851038904008845429591003233828682687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4415724924403540527356679375377915696674464736286604544019767662017875605464581493253271452230547408110332659523248056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32125294388628911034207286458525779368994595082147935567293036399787668807957879794746561 : Int) * (13387879015224242265009 : Int) * (4415724924403540527356679375377915696674464736286604544019767662017875605464581493253271452230547408110332659523248056640625 : Int) = (430089554603426101434952742442482744044954196053430898495234227864771663510950833608144405264360739857753384049 : Int) * 824141168538724318911860218442289833494607334307687129555851038904008845429591003233828682687890625 * 5357971538095850782383025 := rfl
  have hBridge15 : (q11EdgeS003G030082E2LogP4 * (q11EdgeS003G030082E2LogY ^ 2)) = N3.frac (430089554603426101434952742442482744044954196053430898495234227864771663510950833608144405264360739857753384049) (4415724924403540527356679375377915696674464736286604544019767662017875605464581493253271452230547408110332659523248056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4415724924403540527356679375377915696674464736286604544019767662017875605464581493253271452230547408110332659523248056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4415724924403540527356679375377915696674464736286604544019767662017875605464581493253271452230547408110332659523248056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (430089554603426101434952742442482744044954196053430898495234227864771663510950833608144405264360739857753384049 : Int) * 4415724924403540527356679375377915696674464736286604544019767662017875605464581493253271452230547408110332659523248056640625 = (430089554603426101434952742442482744044954196053430898495234227864771663510950833608144405264360739857753384049 : Int) * 4415724924403540527356679375377915696674464736286604544019767662017875605464581493253271452230547408110332659523248056640625 := rfl
  have hBridge19 : (q11EdgeS003G030082E2LogP4 * (q11EdgeS003G030082E2LogY ^ 2)) = q11EdgeS003G030082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082E2LogY ^ 2) 4 q11EdgeS003G030082E2LogP4 q11EdgeS003G030082E2LogP5 q11EdgeS003G030082E2LogP4_exact hBridge19
theorem q11EdgeS003G030082E2LogP6_exact : (q11EdgeS003G030082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G030082E2LogP6 := by
  have hBridge1 : q11EdgeS003G030082E2LogP6 = N3.frac (5757986922742349206385249459799738961545237035409961480157621390204542104733279507543529628531917657917522091085000475044282411441441) (23659328465014622460798901749751986518089260191218751361642614919749806000639641491439467879653324746022740664783461685481183884854126286113525390625) := rfl
  have hBridge2 : q11EdgeS003G030082E2LogP5 = N3.frac (430089554603426101434952742442482744044954196053430898495234227864771663510950833608144405264360739857753384049) (4415724924403540527356679375377915696674464736286604544019767662017875605464581493253271452230547408110332659523248056640625) := rfl
  have hBridge3 : q11EdgeS003G030082E2LogY = N3.frac (115706002503) (2314729258055) := rfl
  have hInt4 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (115706002503 : Int) * (115706002503 : Int) * (5357971538095850782383025 : Int) = (13387879015224242265009 : Int) * 2314729258055 * 2314729258055 := rfl
  have hBridge8 : (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogY) = N3.frac (13387879015224242265009) (5357971538095850782383025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082E2LogY ^ 2) = (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogY) := pow_two q11EdgeS003G030082E2LogY
  have hBridge10 : (q11EdgeS003G030082E2LogY ^ 2) = N3.frac (13387879015224242265009) (5357971538095850782383025) := hBridge9.trans hBridge8
  have hInt11 : (4415724924403540527356679375377915696674464736286604544019767662017875605464581493253271452230547408110332659523248056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23659328465014622460798901749751986518089260191218751361642614919749806000639641491439467879653324746022740664783461685481183884854126286113525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (430089554603426101434952742442482744044954196053430898495234227864771663510950833608144405264360739857753384049 : Int) * (13387879015224242265009 : Int) * (23659328465014622460798901749751986518089260191218751361642614919749806000639641491439467879653324746022740664783461685481183884854126286113525390625 : Int) = (5757986922742349206385249459799738961545237035409961480157621390204542104733279507543529628531917657917522091085000475044282411441441 : Int) * 4415724924403540527356679375377915696674464736286604544019767662017875605464581493253271452230547408110332659523248056640625 * 5357971538095850782383025 := rfl
  have hBridge15 : (q11EdgeS003G030082E2LogP5 * (q11EdgeS003G030082E2LogY ^ 2)) = N3.frac (5757986922742349206385249459799738961545237035409961480157621390204542104733279507543529628531917657917522091085000475044282411441441) (23659328465014622460798901749751986518089260191218751361642614919749806000639641491439467879653324746022740664783461685481183884854126286113525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23659328465014622460798901749751986518089260191218751361642614919749806000639641491439467879653324746022740664783461685481183884854126286113525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23659328465014622460798901749751986518089260191218751361642614919749806000639641491439467879653324746022740664783461685481183884854126286113525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5757986922742349206385249459799738961545237035409961480157621390204542104733279507543529628531917657917522091085000475044282411441441 : Int) * 23659328465014622460798901749751986518089260191218751361642614919749806000639641491439467879653324746022740664783461685481183884854126286113525390625 = (5757986922742349206385249459799738961545237035409961480157621390204542104733279507543529628531917657917522091085000475044282411441441 : Int) * 23659328465014622460798901749751986518089260191218751361642614919749806000639641491439467879653324746022740664783461685481183884854126286113525390625 := rfl
  have hBridge19 : (q11EdgeS003G030082E2LogP5 * (q11EdgeS003G030082E2LogY ^ 2)) = q11EdgeS003G030082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082E2LogY ^ 2) 5 q11EdgeS003G030082E2LogP5 q11EdgeS003G030082E2LogP6 q11EdgeS003G030082E2LogP5_exact hBridge19
def q11EdgeS003G030082E2LogPositive : QI := ⟨((-353558213357 : Rat) / 274877906944), ((-707116426713 : Rat) / 549755813888)⟩
theorem q11EdgeS003G030082E2LogPositive_exact : logPos q11EdgeS003G030082E2LogArgument q11EdgeS003G030082E2LogK = q11EdgeS003G030082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G030082E2LogArgument q11EdgeS003G030082E2LogK q11EdgeS003G030082E2LogDown q11EdgeS003G030082E2LogUp q11EdgeS003G030082E2LogY q11EdgeS003G030082E2LogH0 q11EdgeS003G030082E2LogP6 q11EdgeS003G030082E2LogPositive
    q11EdgeS003G030082E2LogDown_exact q11EdgeS003G030082E2LogUp_exact q11EdgeS003G030082E2LogY_exact q11EdgeS003G030082E2LogH0_exact q11EdgeS003G030082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082E2LogDown = N3.frac (1215217630279) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G030082E2LogUp = N3.frac (151902203785) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G030082E2LogY = N3.frac (115706002503) (2314729258055) := rfl
  have hBridge7 : q11EdgeS003G030082E2LogH0 = N3.frac (48613491104162553679388945367182261907008749118298402406433550567198449316434494170061477984613134940475796698251314361331524) (48572974168438945800923473129157072663419112099152649984217444282196631660110396425785985974536021489213659254755728623046875) := rfl
  have hBridge8 : q11EdgeS003G030082E2LogP6 = N3.frac (5757986922742349206385249459799738961545237035409961480157621390204542104733279507543529628531917657917522091085000475044282411441441) (23659328465014622460798901749751986518089260191218751361642614919749806000639641491439467879653324746022740664783461685481183884854126286113525390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1215217630279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1215217630278 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G030082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2314729258055 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2314729258054 rfl
  have hInt15 : (0 : Int) * 2314729258055 ≤ (115706002503 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115706002503 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G030082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48572974168438945800923473129157072663419112099152649984217444282196631660110396425785985974536021489213659254755728623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (112433284458435361611337948690087479993751844088778487092154752263117311248227460858051519185054401144599069672132311945886219742236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (115706002503 : Int) * (48613491104162553679388945367182261907008749118298402406433550567198449316434494170061477984613134940475796698251314361331524 : Int) * (112433284458435361611337948690087479993751844088778487092154752263117311248227460858051519185054401144599069672132311945886219742236328125 : Int) = (5624872723377800669746249172165721050269555878724733991939701625231440846305088221476672279351526786909369288778785715215265162356804572 : Int) * 2314729258055 * 48572974168438945800923473129157072663419112099152649984217444282196631660110396425785985974536021489213659254755728623046875 := rfl
  have hBridge21 : (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogH0) = N3.frac (5624872723377800669746249172165721050269555878724733991939701625231440846305088221476672279351526786909369288778785715215265162356804572) (112433284458435361611337948690087479993751844088778487092154752263117311248227460858051519185054401144599069672132311945886219742236328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (112433284458435361611337948690087479993751844088778487092154752263117311248227460858051519185054401144599069672132311945886219742236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (112433284458435361611337948690087479993751844088778487092154752263117311248227460858051519185054401144599069672132311945886219742236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (5624872723377800669746249172165721050269555878724733991939701625231440846305088221476672279351526786909369288778785715215265162356804572 : Int) * (112433284458435361611337948690087479993751844088778487092154752263117311248227460858051519185054401144599069672132311945886219742236328125 : Int) = (11249745446755601339492498344331442100539111757449467983879403250462881692610176442953344558703053573818738577557571430430530324713609144 : Int) * 1 * 112433284458435361611337948690087479993751844088778487092154752263117311248227460858051519185054401144599069672132311945886219742236328125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogH0)) = N3.frac (11249745446755601339492498344331442100539111757449467983879403250462881692610176442953344558703053573818738577557571430430530324713609144) (112433284458435361611337948690087479993751844088778487092154752263117311248227460858051519185054401144599069672132311945886219742236328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (23659328465014622460798901749751986518089260191218751361642614919749806000639641491439467879653324746022740664783461685481183884854126286113525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (54764939823902839073410980169762257033279116078683627765538531019262541810090784204900873119013944419975189811151899734468380539451414290160833276941810302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (115706002503 : Int) * (5757986922742349206385249459799738961545237035409961480157621390204542104733279507543529628531917657917522091085000475044282411441441 : Int) * (54764939823902839073410980169762257033279116078683627765538531019262541810090784204900873119013944419975189811151899734468380539451414290160833276941810302734375 : Int) = (666233649295067524898111737577867994163299817166873302654251325409533088452237726847230246580368724742394708838638858951229929734082248183926823 : Int) * 2314729258055 * 23659328465014622460798901749751986518089260191218751361642614919749806000639641491439467879653324746022740664783461685481183884854126286113525390625 := rfl
  have hBridge31 : (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogP6) = N3.frac (666233649295067524898111737577867994163299817166873302654251325409533088452237726847230246580368724742394708838638858951229929734082248183926823) (54764939823902839073410980169762257033279116078683627765538531019262541810090784204900873119013944419975189811151899734468380539451414290160833276941810302734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2314729258055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (115706002503 : Int) * (115706002503 : Int) * (5357971538095850782383025 : Int) = (13387879015224242265009 : Int) * 2314729258055 * 2314729258055 := rfl
  have hBridge36 : (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogY) = N3.frac (13387879015224242265009) (5357971538095850782383025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G030082E2LogY ^ 2) = (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogY) := pow_two q11EdgeS003G030082E2LogY
  have hBridge38 : (q11EdgeS003G030082E2LogY ^ 2) = N3.frac (13387879015224242265009) (5357971538095850782383025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5357971538095850782383025 - (13387879015224242265009 : Int) * 1) * (5357971538095850782383025 : Int) = (5344583659080626540118016 : Int) * 1 * 5357971538095850782383025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G030082E2LogY ^ 2)) = N3.frac (5344583659080626540118016) (5357971538095850782383025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (54764939823902839073410980169762257033279116078683627765538531019262541810090784204900873119013944419975189811151899734468380539451414290160833276941810302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5357971538095850782383025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (54628099532119764099609186655876337460418043016347822202719363265209675531772130334557816538437062412519404367316844090203449895314846497376274953011200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5344583659080626540118016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (666233649295067524898111737577867994163299817166873302654251325409533088452237726847230246580368724742394708838638858951229929734082248183926823 : Int) * 5357971538095850782383025 * (54628099532119764099609186655876337460418043016347822202719363265209675531772130334557816538437062412519404367316844090203449895314846497376274953011200000000000 : Int) = (666233649295067524898111737577867994163299817166873302654251325409533088452237726847230246580368724742394708838638858951229929734082248183926823 : Int) * 54764939823902839073410980169762257033279116078683627765538531019262541810090784204900873119013944419975189811151899734468380539451414290160833276941810302734375 * (5344583659080626540118016 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogP6) / ((1 : Rat) - (q11EdgeS003G030082E2LogY ^ 2))) = N3.frac (666233649295067524898111737577867994163299817166873302654251325409533088452237726847230246580368724742394708838638858951229929734082248183926823) (54628099532119764099609186655876337460418043016347822202719363265209675531772130334557816538437062412519404367316844090203449895314846497376274953011200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (54628099532119764099609186655876337460418043016347822202719363265209675531772130334557816538437062412519404367316844090203449895314846497376274953011200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (27314049766059882049804593327938168730209021508173911101359681632604837765886065167278908269218531206259702183658422045101724947657423248688137476505600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (666233649295067524898111737577867994163299817166873302654251325409533088452237726847230246580368724742394708838638858951229929734082248183926823 : Int) * (27314049766059882049804593327938168730209021508173911101359681632604837765886065167278908269218531206259702183658422045101724947657423248688137476505600000000000 : Int) = (666233649295067524898111737577867994163299817166873302654251325409533088452237726847230246580368724742394708838638858951229929734082248183926823 : Int) * 1 * 54628099532119764099609186655876337460418043016347822202719363265209675531772130334557816538437062412519404367316844090203449895314846497376274953011200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogP6) / ((1 : Rat) - (q11EdgeS003G030082E2LogY ^ 2)))) = N3.frac (666233649295067524898111737577867994163299817166873302654251325409533088452237726847230246580368724742394708838638858951229929734082248183926823) (27314049766059882049804593327938168730209021508173911101359681632604837765886065167278908269218531206259702183658422045101724947657423248688137476505600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge60 : (q11EdgeS003G030082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G030082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS003G030082E2LogK : Rat) = N3.frac (-2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge65 : (q11EdgeS003G030082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((151902203785 : Int) * 1099511627776 - (1215217630279 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G030082E2LogUp - q11EdgeS003G030082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1215217630279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1215217630279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1215217630279 : Int) = (1 : Int) * 1099511627776 * (1215217630279 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G030082E2LogUp - q11EdgeS003G030082E2LogDown) / q11EdgeS003G030082E2LogDown) = N3.frac (1) (1215217630279) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (112433284458435361611337948690087479993751844088778487092154752263117311248227460858051519185054401144599069672132311945886219742236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (27314049766059882049804593327938168730209021508173911101359681632604837765886065167278908269218531206259702183658422045101724947657423248688137476505600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (300454547426658702547850526607319856032299236589913022114956497958653215424746716840067990961403843268856724020242642496118974424231655735569512241561600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((11249745446755601339492498344331442100539111757449467983879403250462881692610176442953344558703053573818738577557571430430530324713609144 : Int) * 27314049766059882049804593327938168730209021508173911101359681632604837765886065167278908269218531206259702183658422045101724947657423248688137476505600000000000 - (666233649295067524898111737577867994163299817166873302654251325409533088452237726847230246580368724742394708838638858951229929734082248183926823 : Int) * 112433284458435361611337948690087479993751844088778487092154752263117311248227460858051519185054401144599069672132311945886219742236328125) * (300454547426658702547850526607319856032299236589913022114956497958653215424746716840067990961403843268856724020242642496118974424231655735569512241561600000000000 : Int) = (30062602841773327440605070916489893758564232275262373349451625004715435880890269133849187309915416930627695835013347557680727072660460539628674004592511505174099 : Int) * 112433284458435361611337948690087479993751844088778487092154752263117311248227460858051519185054401144599069672132311945886219742236328125 * 27314049766059882049804593327938168730209021508173911101359681632604837765886065167278908269218531206259702183658422045101724947657423248688137476505600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogP6) / ((1 : Rat) - (q11EdgeS003G030082E2LogY ^ 2))))) = N3.frac (30062602841773327440605070916489893758564232275262373349451625004715435880890269133849187309915416930627695835013347557680727072660460539628674004592511505174099) (300454547426658702547850526607319856032299236589913022114956497958653215424746716840067990961403843268856724020242642496118974424231655735569512241561600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G030082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (300454547426658702547850526607319856032299236589913022114956497958653215424746716840067990961403843268856724020242642496118974424231655735569512241561600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2934126439713463892068852798899607969065422232323369356591372050377472806882292156641288974232459406922428945510182055626161859611637263042671017984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((30062602841773327440605070916489893758564232275262373349451625004715435880890269133849187309915416930627695835013347557680727072660460539628674004592511505174099 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 300454547426658702547850526607319856032299236589913022114956497958653215424746716840067990961403843268856724020242642496118974424231655735569512241561600000000000) * (2934126439713463892068852798899607969065422232323369356591372050377472806882292156641288974232459406922428945510182055626161859611637263042671017984000000000000000000000 : Int) = (-3773982832310863033165320995726022788270743109189860368824960043480963045785513955206981561396413217904239735859318978080415310121979698596557011126593183676748034599749 : Int) * 300454547426658702547850526607319856032299236589913022114956497958653215424746716840067990961403843268856724020242642496118974424231655735569512241561600000000000 * 250000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogP6) / ((1 : Rat) - (q11EdgeS003G030082E2LogY ^ 2))))) + ((q11EdgeS003G030082E2LogK : Rat) * L2.hi)) = N3.frac (-3773982832310863033165320995726022788270743109189860368824960043480963045785513955206981561396413217904239735859318978080415310121979698596557011126593183676748034599749) (2934126439713463892068852798899607969065422232323369356591372050377472806882292156641288974232459406922428945510182055626161859611637263042671017984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (112433284458435361611337948690087479993751844088778487092154752263117311248227460858051519185054401144599069672132311945886219742236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (27314049766059882049804593327938168730209021508173911101359681632604837765886065167278908269218531206259702183658422045101724947657423248688137476505600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (60090909485331740509570105321463971206459847317982604422991299591730643084949343368013598192280768653771344804048528499223794884846331147113902448312320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((11249745446755601339492498344331442100539111757449467983879403250462881692610176442953344558703053573818738577557571430430530324713609144 : Int) * 27314049766059882049804593327938168730209021508173911101359681632604837765886065167278908269218531206259702183658422045101724947657423248688137476505600000000000 + (666233649295067524898111737577867994163299817166873302654251325409533088452237726847230246580368724742394708838638858951229929734082248183926823 : Int) * 112433284458435361611337948690087479993751844088778487092154752263117311248227460858051519185054401144599069672132311945886219742236328125) * (60090909485331740509570105321463971206459847317982604422991299591730643084949343368013598192280768653771344804048528499223794884846331147113902448312320000000000 : Int) = (6012520568354668419549071081595088303404491797671648988409520535185618854883885628715426651829081513938624120625058378072864304543071493337425630880394310312841 : Int) * 112433284458435361611337948690087479993751844088778487092154752263117311248227460858051519185054401144599069672132311945886219742236328125 * 27314049766059882049804593327938168730209021508173911101359681632604837765886065167278908269218531206259702183658422045101724947657423248688137476505600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogP6) / ((1 : Rat) - (q11EdgeS003G030082E2LogY ^ 2))))) = N3.frac (6012520568354668419549071081595088303404491797671648988409520535185618854883885628715426651829081513938624120625058378072864304543071493337425630880394310312841) (60090909485331740509570105321463971206459847317982604422991299591730643084949343368013598192280768653771344804048528499223794884846331147113902448312320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (60090909485331740509570105321463971206459847317982604422991299591730643084949343368013598192280768653771344804048528499223794884846331147113902448312320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1215217630279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (60090909485331740509570105321463971206459847317982604422991299591730643084949343368013598192280768653771344804048528499223794884846331147113902448312320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((6012520568354668419549071081595088303404491797671648988409520535185618854883885628715426651829081513938624120625058378072864304543071493337425630880394310312841 : Int) * 1215217630279 + (1 : Int) * 60090909485331740509570105321463971206459847317982604422991299591730643084949343368013598192280768653771344804048528499223794884846331147113902448312320000000000) * (60090909485331740509570105321463971206459847317982604422991299591730643084949343368013598192280768653771344804048528499223794884846331147113902448312320000000000 : Int) = (6012520568404117100993509604418832851493083338505156158170902374304893125515931282610859855782177334552555663654502778331304877716058520335695027790474310312841 : Int) * 60090909485331740509570105321463971206459847317982604422991299591730643084949343368013598192280768653771344804048528499223794884846331147113902448312320000000000 * 1215217630279 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogP6) / ((1 : Rat) - (q11EdgeS003G030082E2LogY ^ 2))))) + ((q11EdgeS003G030082E2LogUp - q11EdgeS003G030082E2LogDown) / q11EdgeS003G030082E2LogDown)) = N3.frac (6012520568404117100993509604418832851493083338505156158170902374304893125515931282610859855782177334552555663654502778331304877716058520335695027790474310312841) (60090909485331740509570105321463971206459847317982604422991299591730643084949343368013598192280768653771344804048528499223794884846331147113902448312320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G030082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (60090909485331740509570105321463971206459847317982604422991299591730643084949343368013598192280768653771344804048528499223794884846331147113902448312320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2934126439713463892068852798899607969065422232323369356591372050377472806882292156641288974232459406922428945510182055626161859611637263042671017984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((6012520568404117100993509604418832851493083338505156158170902374304893125515931282610859855782177334552555663654502778331304877716058520335695027790474310312841 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 60090909485331740509570105321463971206459847317982604422991299591730643084949343368013598192280768653771344804048528499223794884846331147113902448312320000000000) * (2934126439713463892068852798899607969065422232323369356591372050377472806882292156641288974232459406922428945510182055626161859611637263042671017984000000000000000000000 : Int) = (-3773982832308448403624662927362179156395773524517223189591879131957634375952317663457739194210427249390419243035276263036338056567679724504349598204636900885134313657531 : Int) * 60090909485331740509570105321463971206459847317982604422991299591730643084949343368013598192280768653771344804048528499223794884846331147113902448312320000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogP6) / ((1 : Rat) - (q11EdgeS003G030082E2LogY ^ 2))))) + ((q11EdgeS003G030082E2LogUp - q11EdgeS003G030082E2LogDown) / q11EdgeS003G030082E2LogDown)) + ((q11EdgeS003G030082E2LogK : Rat) * L2.lo)) = N3.frac (-3773982832308448403624662927362179156395773524517223189591879131957634375952317663457739194210427249390419243035276263036338056567679724504349598204636900885134313657531) (2934126439713463892068852798899607969065422232323369356591372050377472806882292156641288974232459406922428945510182055626161859611637263042671017984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2934126439713463892068852798899607969065422232323369356591372050377472806882292156641288974232459406922428945510182055626161859611637263042671017984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1414232853428 : Int) * 2934126439713463892068852798899607969065422232323369356591372050377472806882292156641288974232459406922428945510182055626161859611637263042671017984000000000000000000000 ≤ (-3773982832310863033165320995726022788270743109189860368824960043480963045785513955206981561396413217904239735859318978080415310121979698596557011126593183676748034599749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1714797547393550306028381747925081845829500418508992784986916428887167761561799098097852404274444195025810027943206508018766908202581073204009063384615875021208368971776 rfl
  have hInt114 : (-3773982832310863033165320995726022788270743109189860368824960043480963045785513955206981561396413217904239735859318978080415310121979698596557011126593183676748034599749 : Int) * 1099511627776 < ((-1414232853428 : Int)+1) * 2934126439713463892068852798899607969065422232323369356591372050377472806882292156641288974232459406922428945510182055626161859611637263042671017984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1219328892319913586040471050974526123235921813814376571604455621490305045320493058543436569958015211896618917566975547607394951409056189838661954599384124978791631028223 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogP6) / ((1 : Rat) - (q11EdgeS003G030082E2LogY ^ 2))))) + ((q11EdgeS003G030082E2LogK : Rat) * L2.hi))) = N3.frac (-1414232853428) 1099511627776 := root129_rdn_cert (-1414232853428 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2934126439713463892068852798899607969065422232323369356591372050377472806882292156641288974232459406922428945510182055626161859611637263042671017984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1414232853426 : Int)-1) * 2934126439713463892068852798899607969065422232323369356591372050377472806882292156641288974232459406922428945510182055626161859611637263042671017984000000000000000000000 < (-3773982832308448403624662927362179156395773524517223189591879131957634375952317663457739194210427249390419243035276263036338056567679724504349598204636900885134313657531 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1435584364405054334917129655805000830666043211407479764924485944656216096815980500863484206168638405733113849500929095776451166908544308995266987917995590015541988818943 rfl
  have hInt118 : (-3773982832308448403624662927362179156395773524517223189591879131957634375952317663457739194210427249390419243035276263036338056567679724504349598204636900885134313657531 : Int) * 1099511627776 ≤ (-1414232853426 : Int) * 2934126439713463892068852798899607969065422232323369356591372050377472806882292156641288974232459406922428945510182055626161859611637263042671017984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1498542075308409557151723143094607138399379020915889591666886105721256710066311655777804768063821001189315096009252959849710692703092954047404030066004409984458011181056 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogP6) / ((1 : Rat) - (q11EdgeS003G030082E2LogY ^ 2))))) + ((q11EdgeS003G030082E2LogUp - q11EdgeS003G030082E2LogDown) / q11EdgeS003G030082E2LogDown)) + ((q11EdgeS003G030082E2LogK : Rat) * L2.lo))) = N3.frac (-1414232853426) 1099511627776 := root129_rup_cert (-1414232853426 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G030082E2LogPositive.lo = N3.frac (-353558213357) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G030082E2LogPositive.hi = N3.frac (-707116426713) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1414232853428 : Int) * 274877906944 = (-353558213357 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogP6) / ((1 : Rat) - (q11EdgeS003G030082E2LogY ^ 2))))) + ((q11EdgeS003G030082E2LogK : Rat) * L2.hi))) = q11EdgeS003G030082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1414232853426 : Int) * 549755813888 = (-707116426713 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082E2LogY * q11EdgeS003G030082E2LogP6) / ((1 : Rat) - (q11EdgeS003G030082E2LogY ^ 2))))) + ((q11EdgeS003G030082E2LogUp - q11EdgeS003G030082E2LogDown) / q11EdgeS003G030082E2LogDown)) + ((q11EdgeS003G030082E2LogK : Rat) * L2.lo))) = q11EdgeS003G030082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G030082E2LogValue : QI := ⟨((-353558213357 : Rat) / 274877906944), ((-707116426713 : Rat) / 549755813888)⟩
theorem q11EdgeS003G030082E2LogValue_exact : logI q11EdgeS003G030082E2LogArgument = q11EdgeS003G030082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G030082E2LogArgument q11EdgeS003G030082E2LogK q11EdgeS003G030082E2LogPositive q11EdgeS003G030082E2LogValue q11EdgeS003G030082E2LogK_exact q11EdgeS003G030082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082E2LogArgument = N3.frac (27611795471004617075695315466925361) (99931039272867182911115034025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99931039272867182911115034025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99931039272867182911115034024999999 rfl
  have hInt7 : (0 : Int) * 99931039272867182911115034025000000 < (27611795471004617075695315466925361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27611795471004617075695315466925360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G030082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082E2LogPositive.lo = N3.frac (-353558213357) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G030082E2LogPositive.hi = N3.frac (-707116426713) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G030082E2LogValue.lo = N3.frac (-353558213357) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G030082E2LogValue.hi = N3.frac (-707116426713) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-353558213357 : Int) * 274877906944 = (-353558213357 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G030082E2LogPositive.lo = q11EdgeS003G030082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-707116426713 : Int) * 549755813888 = (-707116426713 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G030082E2LogPositive.hi = q11EdgeS003G030082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G030082E2AtanMagnitude : Rat := ((100493950534587481 : Rat) / 132335790234375000)
def q11EdgeS003G030082E2AtanReduced : Rat := ((100493950534587481 : Rat) / 132335790234375000)
def q11EdgeS003G030082E2AtanRatio : Rat := ((4968431435224924 : Rat) / 830825012541262443)
def q11EdgeS003G030082E2AtanDown : Rat := ((3287604521 : Rat) / 549755813888)
def q11EdgeS003G030082E2AtanUp : Rat := ((6575209043 : Rat) / 1099511627776)
def q11EdgeS003G030082E2AtanIndex : Nat := 3
theorem q11EdgeS003G030082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G030082E2AtanArgument = q11EdgeS003G030082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G030082E2AtanArgument = N3.frac (100493950534587481) (132335790234375000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt5 : (0 : Int) * 132335790234375000 ≤ (100493950534587481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100493950534587481 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G030082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G030082E2AtanMagnitude = N3.frac (100493950534587481) (132335790234375000) := rfl
  have hInt8 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (100493950534587481 : Int) * 132335790234375000 = (100493950534587481 : Int) * 132335790234375000 := rfl
  have hBridge11 : q11EdgeS003G030082E2AtanArgument = q11EdgeS003G030082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G030082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G030082E2AtanMagnitude = q11EdgeS003G030082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G030082E2AtanMagnitude = N3.frac (100493950534587481) (132335790234375000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (100493950534587481 : Int) * 1 ≤ (1 : Int) * 132335790234375000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31841839699787519 rfl
  have hBridge6 : q11EdgeS003G030082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G030082E2AtanReduced = N3.frac (100493950534587481) (132335790234375000) := rfl
  have hInt8 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (100493950534587481 : Int) * 132335790234375000 = (100493950534587481 : Int) * 132335790234375000 := rfl
  have hBridge11 : q11EdgeS003G030082E2AtanMagnitude = q11EdgeS003G030082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G030082E2AtanIndex_exact : atIdx q11EdgeS003G030082E2AtanReduced = q11EdgeS003G030082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G030082E2AtanReduced = N3.frac (100493950534587481) (132335790234375000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt12 : (1 : Int) * 132335790234375000 ≤ (100493950534587481 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 671615814042324848 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G030082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt24 : (3 : Int) * 132335790234375000 ≤ (100493950534587481 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 406944233573574848 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G030082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt36 : (5 : Int) * 132335790234375000 ≤ (100493950534587481 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142272653104824848 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS003G030082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS003G030082E2AtanIndex]
theorem q11EdgeS003G030082E2AtanRatio_exact : (q11EdgeS003G030082E2AtanReduced - (q11EdgeS003G030082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G030082E2AtanReduced * ((q11EdgeS003G030082E2AtanIndex : Rat) / 4)) = q11EdgeS003G030082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G030082E2AtanReduced = N3.frac (100493950534587481) (132335790234375000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS003G030082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS003G030082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G030082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G030082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((100493950534587481 : Int) * 4 - (3 : Int) * 132335790234375000) * (132335790234375000 : Int) = (1242107858806231 : Int) * 132335790234375000 * 4 := rfl
  have hBridge16 : (q11EdgeS003G030082E2AtanReduced - ((q11EdgeS003G030082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (1242107858806231) (132335790234375000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (176447720312500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100493950534587481 : Int) * (3 : Int) * (176447720312500000 : Int) = (100493950534587481 : Int) * 132335790234375000 * 4 := rfl
  have hBridge22 : (q11EdgeS003G030082E2AtanReduced * ((q11EdgeS003G030082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (100493950534587481) (176447720312500000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (176447720312500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176447720312500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 176447720312500000 + (100493950534587481 : Int) * 1) * (176447720312500000 : Int) = (276941670847087481 : Int) * 1 * 176447720312500000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G030082E2AtanReduced * ((q11EdgeS003G030082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (276941670847087481) (176447720312500000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (176447720312500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (830825012541262443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (276941670847087481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1242107858806231 : Int) * 176447720312500000 * (830825012541262443 : Int) = (4968431435224924 : Int) * 132335790234375000 * (276941670847087481 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G030082E2AtanReduced - ((q11EdgeS003G030082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082E2AtanReduced * ((q11EdgeS003G030082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4968431435224924) (830825012541262443) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G030082E2AtanRatio = N3.frac (4968431435224924) (830825012541262443) := rfl
  have hInt35 : (830825012541262443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (830825012541262443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4968431435224924 : Int) * 830825012541262443 = (4968431435224924 : Int) * 830825012541262443 := rfl
  have hBridge38 : ((q11EdgeS003G030082E2AtanReduced - ((q11EdgeS003G030082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082E2AtanReduced * ((q11EdgeS003G030082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G030082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G030082E2AtanDown_exact : rdn q11EdgeS003G030082E2AtanRatio = q11EdgeS003G030082E2AtanDown := by
  have hBridge1 : q11EdgeS003G030082E2AtanRatio = N3.frac (4968431435224924) (830825012541262443) := rfl
  have hInt2 : 0 < (830825012541262443 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (6575209042 : Int) * 830825012541262443 ≤ (4968431435224924 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56531878617279418 rfl
  have hInt4 : (4968431435224924 : Int) * 1099511627776 < ((6575209042 : Int)+1) * 830825012541262443 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 774293133923983024 rfl
  have hBridge5 : (rdn q11EdgeS003G030082E2AtanRatio) = N3.frac (6575209042) 1099511627776 := root129_rdn_cert (6575209042 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082E2AtanDown = N3.frac (3287604521) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6575209042 : Int) * 549755813888 = (3287604521 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G030082E2AtanRatio) = q11EdgeS003G030082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G030082E2AtanUp_exact : rup q11EdgeS003G030082E2AtanRatio = q11EdgeS003G030082E2AtanUp := by
  have hBridge1 : q11EdgeS003G030082E2AtanRatio = N3.frac (4968431435224924) (830825012541262443) := rfl
  have hInt2 : 0 < (830825012541262443 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((6575209043 : Int)-1) * 830825012541262443 < (4968431435224924 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56531878617279417 rfl
  have hInt4 : (4968431435224924 : Int) * 1099511627776 ≤ (6575209043 : Int) * 830825012541262443 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 774293133923983025 rfl
  have hBridge5 : (rup q11EdgeS003G030082E2AtanRatio) = N3.frac (6575209043) 1099511627776 := root129_rup_cert (6575209043 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082E2AtanUp = N3.frac (6575209043) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6575209043 : Int) * 1099511627776 = (6575209043 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G030082E2AtanRatio) = q11EdgeS003G030082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G030082E2AtanH0 : Rat := ((8737684736635589327730443194741816521403788023206834330688951122349458291100473576561127090207945131806528600663080979157 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G030082E2AtanH1 : Rat := ((9636765983657181135926713729616368562375356031516039732072253240999799991636299090102909612607483 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G030082E2AtanH2 : Rat := ((19131152185409108376573389603766764850728160174642424466178853498387556917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G030082E2AtanH3 : Rat := ((9042789858498609217936967665038658965263777699359 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G030082E2AtanH4 : Rat := ((3324448728848851733687015 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G030082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082E2AtanP1 : Rat := ((10808343486499639441 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G030082E2AtanP2 : Rat := ((116820288922159181591211702223002792481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G030082E2AtanP3 : Rat := ((1262633808862825175260990222572214456883185701342645843121 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G030082E2AtanP4 : Rat := ((13646979903856747201036854838296212473560854851404361158619870778323950135361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G030082E2AtanP5 : Rat := ((147501246354241549297976641353030820198887877750474997678198306151314361010491895970989644373201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G030082E2AtanP6 : Rat := ((1594244135283445338100570240218403883370572820588654622621943451831203603738592030224389933772518999450100943020641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G030082E2AtanH6_exact : hsum (-q11EdgeS003G030082E2AtanDown ^ 2) 6 0 = q11EdgeS003G030082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G030082E2AtanDown = N3.frac (3287604521) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3287604521 : Int) * (3287604521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10808343486499639441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanDown) = N3.frac (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082E2AtanDown ^ 2) = (q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanDown) := pow_two q11EdgeS003G030082E2AtanDown
  have hBridge8 : (q11EdgeS003G030082E2AtanDown ^ 2) = N3.frac (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082E2AtanDown ^ 2)) = N3.frac (-10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G030082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G030082E2AtanH5_exact : hsum (-q11EdgeS003G030082E2AtanDown ^ 2) 5 1 = q11EdgeS003G030082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G030082E2AtanDown = N3.frac (3287604521) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3287604521 : Int) * (3287604521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10808343486499639441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanDown) = N3.frac (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082E2AtanDown ^ 2) = (q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanDown) := pow_two q11EdgeS003G030082E2AtanDown
  have hBridge8 : (q11EdgeS003G030082E2AtanDown ^ 2) = N3.frac (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082E2AtanDown ^ 2)) = N3.frac (-10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10808343486499639441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082E2AtanDown ^ 2)) * q11EdgeS003G030082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082E2AtanDown ^ 2)) * q11EdgeS003G030082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082E2AtanDown ^ 2)) * q11EdgeS003G030082E2AtanH6)) = q11EdgeS003G030082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082E2AtanDown ^ 2) 5 0 q11EdgeS003G030082E2AtanH6 q11EdgeS003G030082E2AtanH5 q11EdgeS003G030082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f75e38ea2a6b08a8 : q11EdgeS003G030082E2AtanH4 = N3.frac (3324448728848851733687015) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G030082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082E2AtanH4_exact : hsum (-q11EdgeS003G030082E2AtanDown ^ 2) 4 2 = q11EdgeS003G030082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G030082E2AtanDown = N3.frac (3287604521) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3287604521 : Int) * (3287604521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10808343486499639441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanDown) = N3.frac (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082E2AtanDown ^ 2) = (q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanDown) := pow_two q11EdgeS003G030082E2AtanDown
  have hBridge8 : (q11EdgeS003G030082E2AtanDown ^ 2) = N3.frac (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082E2AtanDown ^ 2)) = N3.frac (-10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082E2AtanH4 = N3.frac (3324448728848851733687015) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f75e38ea2a6b08a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10808343486499639441 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-10808343486499639441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082E2AtanDown ^ 2)) * q11EdgeS003G030082E2AtanH5) = N3.frac (-10808343486499639441) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-10808343486499639441 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324448728848851733687015 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082E2AtanDown ^ 2)) * q11EdgeS003G030082E2AtanH5)) = N3.frac (3324448728848851733687015) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324448728848851733687015 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324448728848851733687015 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082E2AtanDown ^ 2)) * q11EdgeS003G030082E2AtanH5)) = q11EdgeS003G030082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082E2AtanDown ^ 2) 4 1 q11EdgeS003G030082E2AtanH5 q11EdgeS003G030082E2AtanH4 q11EdgeS003G030082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ccbdf5524fa92ea9 : q11EdgeS003G030082E2AtanH3 = N3.frac (9042789858498609217936967665038658965263777699359) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G030082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082E2AtanH3_exact : hsum (-q11EdgeS003G030082E2AtanDown ^ 2) 3 3 = q11EdgeS003G030082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G030082E2AtanDown = N3.frac (3287604521) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3287604521 : Int) * (3287604521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10808343486499639441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanDown) = N3.frac (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082E2AtanDown ^ 2) = (q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanDown) := pow_two q11EdgeS003G030082E2AtanDown
  have hBridge8 : (q11EdgeS003G030082E2AtanDown ^ 2) = N3.frac (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082E2AtanDown ^ 2)) = N3.frac (-10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082E2AtanH3 = N3.frac (9042789858498609217936967665038658965263777699359) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ccbdf5524fa92ea9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082E2AtanH4 = N3.frac (3324448728848851733687015) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f75e38ea2a6b08a8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10808343486499639441 : Int) * (3324448728848851733687015 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-35931783764655492618891056191745551043558615 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082E2AtanDown ^ 2)) * q11EdgeS003G030082E2AtanH4) = N3.frac (-35931783764655492618891056191745551043558615) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-35931783764655492618891056191745551043558615 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042789858498609217936967665038658965263777699359 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082E2AtanDown ^ 2)) * q11EdgeS003G030082E2AtanH4)) = N3.frac (9042789858498609217936967665038658965263777699359) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042789858498609217936967665038658965263777699359 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042789858498609217936967665038658965263777699359 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082E2AtanDown ^ 2)) * q11EdgeS003G030082E2AtanH4)) = q11EdgeS003G030082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082E2AtanDown ^ 2) 3 2 q11EdgeS003G030082E2AtanH4 q11EdgeS003G030082E2AtanH3 q11EdgeS003G030082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6122c900e3ef3010 : q11EdgeS003G030082E2AtanH2 = N3.frac (19131152185409108376573389603766764850728160174642424466178853498387556917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G030082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082E2AtanH2_exact : hsum (-q11EdgeS003G030082E2AtanDown ^ 2) 2 4 = q11EdgeS003G030082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G030082E2AtanDown = N3.frac (3287604521) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3287604521 : Int) * (3287604521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10808343486499639441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanDown) = N3.frac (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082E2AtanDown ^ 2) = (q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanDown) := pow_two q11EdgeS003G030082E2AtanDown
  have hBridge8 : (q11EdgeS003G030082E2AtanDown ^ 2) = N3.frac (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082E2AtanDown ^ 2)) = N3.frac (-10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082E2AtanH2 = N3.frac (19131152185409108376573389603766764850728160174642424466178853498387556917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6122c900e3ef3010
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082E2AtanH3 = N3.frac (9042789858498609217936967665038658965263777699359) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ccbdf5524fa92ea9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10808343486499639441 : Int) * (9042789858498609217936967665038658965263777699359 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-97737578866888439150729293029940693262779242777412946332729996818319 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082E2AtanDown ^ 2)) * q11EdgeS003G030082E2AtanH3) = N3.frac (-97737578866888439150729293029940693262779242777412946332729996818319) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-97737578866888439150729293029940693262779242777412946332729996818319 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131152185409108376573389603766764850728160174642424466178853498387556917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082E2AtanDown ^ 2)) * q11EdgeS003G030082E2AtanH3)) = N3.frac (19131152185409108376573389603766764850728160174642424466178853498387556917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131152185409108376573389603766764850728160174642424466178853498387556917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131152185409108376573389603766764850728160174642424466178853498387556917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082E2AtanDown ^ 2)) * q11EdgeS003G030082E2AtanH3)) = q11EdgeS003G030082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082E2AtanDown ^ 2) 2 3 q11EdgeS003G030082E2AtanH3 q11EdgeS003G030082E2AtanH2 q11EdgeS003G030082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e9a5fb6e6dfaf48d : q11EdgeS003G030082E2AtanH1 = N3.frac (9636765983657181135926713729616368562375356031516039732072253240999799991636299090102909612607483) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G030082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082E2AtanH1_exact : hsum (-q11EdgeS003G030082E2AtanDown ^ 2) 1 5 = q11EdgeS003G030082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G030082E2AtanDown = N3.frac (3287604521) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3287604521 : Int) * (3287604521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10808343486499639441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanDown) = N3.frac (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082E2AtanDown ^ 2) = (q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanDown) := pow_two q11EdgeS003G030082E2AtanDown
  have hBridge8 : (q11EdgeS003G030082E2AtanDown ^ 2) = N3.frac (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082E2AtanDown ^ 2)) = N3.frac (-10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082E2AtanH1 = N3.frac (9636765983657181135926713729616368562375356031516039732072253240999799991636299090102909612607483) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e9a5fb6e6dfaf48d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082E2AtanH2 = N3.frac (19131152185409108376573389603766764850728160174642424466178853498387556917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6122c900e3ef3010
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10808343486499639441 : Int) * (19131152185409108376573389603766764850728160174642424466178853498387556917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-206776064112399878950608765790392179814762710264757337250888041855411788075266446001365563397 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082E2AtanDown ^ 2)) * q11EdgeS003G030082E2AtanH2) = N3.frac (-206776064112399878950608765790392179814762710264757337250888041855411788075266446001365563397) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-206776064112399878950608765790392179814762710264757337250888041855411788075266446001365563397 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636765983657181135926713729616368562375356031516039732072253240999799991636299090102909612607483 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082E2AtanDown ^ 2)) * q11EdgeS003G030082E2AtanH2)) = N3.frac (9636765983657181135926713729616368562375356031516039732072253240999799991636299090102909612607483) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636765983657181135926713729616368562375356031516039732072253240999799991636299090102909612607483 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636765983657181135926713729616368562375356031516039732072253240999799991636299090102909612607483 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082E2AtanDown ^ 2)) * q11EdgeS003G030082E2AtanH2)) = q11EdgeS003G030082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082E2AtanDown ^ 2) 1 4 q11EdgeS003G030082E2AtanH2 q11EdgeS003G030082E2AtanH1 q11EdgeS003G030082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2d63fbd4d41fe742 : q11EdgeS003G030082E2AtanH0 = N3.frac (8737684736635589327730443194741816521403788023206834330688951122349458291100473576561127090207945131806528600663080979157) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G030082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082E2AtanH0_exact : hsum (-q11EdgeS003G030082E2AtanDown ^ 2) 0 6 = q11EdgeS003G030082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G030082E2AtanDown = N3.frac (3287604521) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3287604521 : Int) * (3287604521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10808343486499639441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanDown) = N3.frac (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082E2AtanDown ^ 2) = (q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanDown) := pow_two q11EdgeS003G030082E2AtanDown
  have hBridge8 : (q11EdgeS003G030082E2AtanDown ^ 2) = N3.frac (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082E2AtanDown ^ 2)) = N3.frac (-10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082E2AtanH0 = N3.frac (8737684736635589327730443194741816521403788023206834330688951122349458291100473576561127090207945131806528600663080979157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2d63fbd4d41fe742
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082E2AtanH1 = N3.frac (9636765983657181135926713729616368562375356031516039732072253240999799991636299090102909612607483) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e9a5fb6e6dfaf48d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10808343486499639441 : Int) * (9636765983657181135926713729616368562375356031516039732072253240999799991636299090102909612607483 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-104157476850382384556737866031276010694957411583122395262422976072968946747848626100594475333760698749222467358537003 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082E2AtanDown ^ 2)) * q11EdgeS003G030082E2AtanH1) = N3.frac (-104157476850382384556737866031276010694957411583122395262422976072968946747848626100594475333760698749222467358537003) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-104157476850382384556737866031276010694957411583122395262422976072968946747848626100594475333760698749222467358537003 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737684736635589327730443194741816521403788023206834330688951122349458291100473576561127090207945131806528600663080979157 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082E2AtanDown ^ 2)) * q11EdgeS003G030082E2AtanH1)) = N3.frac (8737684736635589327730443194741816521403788023206834330688951122349458291100473576561127090207945131806528600663080979157) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737684736635589327730443194741816521403788023206834330688951122349458291100473576561127090207945131806528600663080979157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737684736635589327730443194741816521403788023206834330688951122349458291100473576561127090207945131806528600663080979157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082E2AtanDown ^ 2)) * q11EdgeS003G030082E2AtanH1)) = q11EdgeS003G030082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082E2AtanDown ^ 2) 0 5 q11EdgeS003G030082E2AtanH1 q11EdgeS003G030082E2AtanH0 q11EdgeS003G030082E2AtanH1_exact hBridge33
theorem q11EdgeS003G030082E2AtanP0_exact : (q11EdgeS003G030082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G030082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G030082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_53b00bb438a31ebd : q11EdgeS003G030082E2AtanP1 = N3.frac (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G030082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082E2AtanP1_exact : (q11EdgeS003G030082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G030082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G030082E2AtanP1 = N3.frac (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_53b00bb438a31ebd
  have hBridge2 : q11EdgeS003G030082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082E2AtanDown = N3.frac (3287604521) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3287604521 : Int) * (3287604521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10808343486499639441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanDown) = N3.frac (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082E2AtanDown ^ 2) = (q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanDown) := pow_two q11EdgeS003G030082E2AtanDown
  have hBridge10 : (q11EdgeS003G030082E2AtanDown ^ 2) = N3.frac (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10808343486499639441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10808343486499639441 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082E2AtanP0 * (q11EdgeS003G030082E2AtanDown ^ 2)) = N3.frac (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10808343486499639441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (10808343486499639441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082E2AtanP0 * (q11EdgeS003G030082E2AtanDown ^ 2)) = q11EdgeS003G030082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082E2AtanDown ^ 2) 0 q11EdgeS003G030082E2AtanP0 q11EdgeS003G030082E2AtanP1 q11EdgeS003G030082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_93cff55d7f677bb7 : q11EdgeS003G030082E2AtanP2 = N3.frac (116820288922159181591211702223002792481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G030082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082E2AtanP2_exact : (q11EdgeS003G030082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G030082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G030082E2AtanP2 = N3.frac (116820288922159181591211702223002792481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_93cff55d7f677bb7
  have hBridge2 : q11EdgeS003G030082E2AtanP1 = N3.frac (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_53b00bb438a31ebd
  have hBridge3 : q11EdgeS003G030082E2AtanDown = N3.frac (3287604521) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3287604521 : Int) * (3287604521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10808343486499639441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanDown) = N3.frac (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082E2AtanDown ^ 2) = (q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanDown) := pow_two q11EdgeS003G030082E2AtanDown
  have hBridge10 : (q11EdgeS003G030082E2AtanDown ^ 2) = N3.frac (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10808343486499639441 : Int) * (10808343486499639441 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (116820288922159181591211702223002792481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082E2AtanP1 * (q11EdgeS003G030082E2AtanDown ^ 2)) = N3.frac (116820288922159181591211702223002792481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (116820288922159181591211702223002792481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (116820288922159181591211702223002792481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082E2AtanP1 * (q11EdgeS003G030082E2AtanDown ^ 2)) = q11EdgeS003G030082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082E2AtanDown ^ 2) 1 q11EdgeS003G030082E2AtanP1 q11EdgeS003G030082E2AtanP2 q11EdgeS003G030082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5060a064d598075a : q11EdgeS003G030082E2AtanP3 = N3.frac (1262633808862825175260990222572214456883185701342645843121) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G030082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082E2AtanP3_exact : (q11EdgeS003G030082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G030082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G030082E2AtanP3 = N3.frac (1262633808862825175260990222572214456883185701342645843121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5060a064d598075a
  have hBridge2 : q11EdgeS003G030082E2AtanP2 = N3.frac (116820288922159181591211702223002792481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_93cff55d7f677bb7
  have hBridge3 : q11EdgeS003G030082E2AtanDown = N3.frac (3287604521) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3287604521 : Int) * (3287604521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10808343486499639441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanDown) = N3.frac (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082E2AtanDown ^ 2) = (q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanDown) := pow_two q11EdgeS003G030082E2AtanDown
  have hBridge10 : (q11EdgeS003G030082E2AtanDown ^ 2) = N3.frac (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (116820288922159181591211702223002792481 : Int) * (10808343486499639441 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1262633808862825175260990222572214456883185701342645843121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082E2AtanP2 * (q11EdgeS003G030082E2AtanDown ^ 2)) = N3.frac (1262633808862825175260990222572214456883185701342645843121) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1262633808862825175260990222572214456883185701342645843121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1262633808862825175260990222572214456883185701342645843121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082E2AtanP2 * (q11EdgeS003G030082E2AtanDown ^ 2)) = q11EdgeS003G030082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082E2AtanDown ^ 2) 2 q11EdgeS003G030082E2AtanP2 q11EdgeS003G030082E2AtanP3 q11EdgeS003G030082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a922130ba2b765d1 : q11EdgeS003G030082E2AtanP4 = N3.frac (13646979903856747201036854838296212473560854851404361158619870778323950135361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G030082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082E2AtanP4_exact : (q11EdgeS003G030082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G030082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G030082E2AtanP4 = N3.frac (13646979903856747201036854838296212473560854851404361158619870778323950135361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a922130ba2b765d1
  have hBridge2 : q11EdgeS003G030082E2AtanP3 = N3.frac (1262633808862825175260990222572214456883185701342645843121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5060a064d598075a
  have hBridge3 : q11EdgeS003G030082E2AtanDown = N3.frac (3287604521) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3287604521 : Int) * (3287604521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10808343486499639441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanDown) = N3.frac (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082E2AtanDown ^ 2) = (q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanDown) := pow_two q11EdgeS003G030082E2AtanDown
  have hBridge10 : (q11EdgeS003G030082E2AtanDown ^ 2) = N3.frac (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1262633808862825175260990222572214456883185701342645843121 : Int) * (10808343486499639441 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (13646979903856747201036854838296212473560854851404361158619870778323950135361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082E2AtanP3 * (q11EdgeS003G030082E2AtanDown ^ 2)) = N3.frac (13646979903856747201036854838296212473560854851404361158619870778323950135361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13646979903856747201036854838296212473560854851404361158619870778323950135361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (13646979903856747201036854838296212473560854851404361158619870778323950135361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082E2AtanP3 * (q11EdgeS003G030082E2AtanDown ^ 2)) = q11EdgeS003G030082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082E2AtanDown ^ 2) 3 q11EdgeS003G030082E2AtanP3 q11EdgeS003G030082E2AtanP4 q11EdgeS003G030082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_18c17328dd137d74 : q11EdgeS003G030082E2AtanP5 = N3.frac (147501246354241549297976641353030820198887877750474997678198306151314361010491895970989644373201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G030082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082E2AtanP5_exact : (q11EdgeS003G030082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G030082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G030082E2AtanP5 = N3.frac (147501246354241549297976641353030820198887877750474997678198306151314361010491895970989644373201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_18c17328dd137d74
  have hBridge2 : q11EdgeS003G030082E2AtanP4 = N3.frac (13646979903856747201036854838296212473560854851404361158619870778323950135361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a922130ba2b765d1
  have hBridge3 : q11EdgeS003G030082E2AtanDown = N3.frac (3287604521) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3287604521 : Int) * (3287604521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10808343486499639441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanDown) = N3.frac (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082E2AtanDown ^ 2) = (q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanDown) := pow_two q11EdgeS003G030082E2AtanDown
  have hBridge10 : (q11EdgeS003G030082E2AtanDown ^ 2) = N3.frac (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13646979903856747201036854838296212473560854851404361158619870778323950135361 : Int) * (10808343486499639441 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (147501246354241549297976641353030820198887877750474997678198306151314361010491895970989644373201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082E2AtanP4 * (q11EdgeS003G030082E2AtanDown ^ 2)) = N3.frac (147501246354241549297976641353030820198887877750474997678198306151314361010491895970989644373201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (147501246354241549297976641353030820198887877750474997678198306151314361010491895970989644373201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (147501246354241549297976641353030820198887877750474997678198306151314361010491895970989644373201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082E2AtanP4 * (q11EdgeS003G030082E2AtanDown ^ 2)) = q11EdgeS003G030082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082E2AtanDown ^ 2) 4 q11EdgeS003G030082E2AtanP4 q11EdgeS003G030082E2AtanP5 q11EdgeS003G030082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cf7aa95a078dbd17 : q11EdgeS003G030082E2AtanP6 = N3.frac (1594244135283445338100570240218403883370572820588654622621943451831203603738592030224389933772518999450100943020641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G030082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082E2AtanP6_exact : (q11EdgeS003G030082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G030082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G030082E2AtanP6 = N3.frac (1594244135283445338100570240218403883370572820588654622621943451831203603738592030224389933772518999450100943020641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cf7aa95a078dbd17
  have hBridge2 : q11EdgeS003G030082E2AtanP5 = N3.frac (147501246354241549297976641353030820198887877750474997678198306151314361010491895970989644373201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_18c17328dd137d74
  have hBridge3 : q11EdgeS003G030082E2AtanDown = N3.frac (3287604521) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3287604521 : Int) * (3287604521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10808343486499639441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanDown) = N3.frac (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082E2AtanDown ^ 2) = (q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanDown) := pow_two q11EdgeS003G030082E2AtanDown
  have hBridge10 : (q11EdgeS003G030082E2AtanDown ^ 2) = N3.frac (10808343486499639441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (147501246354241549297976641353030820198887877750474997678198306151314361010491895970989644373201 : Int) * (10808343486499639441 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1594244135283445338100570240218403883370572820588654622621943451831203603738592030224389933772518999450100943020641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082E2AtanP5 * (q11EdgeS003G030082E2AtanDown ^ 2)) = N3.frac (1594244135283445338100570240218403883370572820588654622621943451831203603738592030224389933772518999450100943020641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1594244135283445338100570240218403883370572820588654622621943451831203603738592030224389933772518999450100943020641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1594244135283445338100570240218403883370572820588654622621943451831203603738592030224389933772518999450100943020641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082E2AtanP5 * (q11EdgeS003G030082E2AtanDown ^ 2)) = q11EdgeS003G030082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082E2AtanDown ^ 2) 5 q11EdgeS003G030082E2AtanP5 q11EdgeS003G030082E2AtanP6 q11EdgeS003G030082E2AtanP5_exact hBridge19
def q11EdgeS003G030082E2AtanSeries : QI := ⟨((112864913748847775261670402714493352376469395625477396839015752583428655276950619929408772749889952636293258645666517599915460503693975972751525256324633519 : Rat) / (45045 * 2 ^ 507)), ((112864913766013200487376441576814204068922962694031258744265420350636190902277127216966922942379975067453741181580789615223338616401379485180693174252285009 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G030082E2AtanShifted : QI := ⟨((1169017558188234948377695994692736202084174777409643798929411762061509966083770979027534664116417840542755134655675295218383919959009304239696604700074948916243665271180927 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1169017558189871970896290700607586829090791447607601272683639809795827821619844443356879615230161454624397690455487924648052553851124203328313097201050524902519448761479553 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G030082E2AtanPositive : QI := ⟨((1169017558188234948377695994692736202084174777409643798929411762061509966083770979027534664116417840542755134655675295218383919959009304239696604700074948916243665271180927 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1169017558189871970896290700607586829090791447607601272683639809795827821619844443356879615230161454624397690455487924648052553851124203328313097201050524902519448761479553 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G030082E2AtanValue : QI := ⟨((178528020567 : Rat) / 274877906944), ((357056041135 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_88ecd7ee827d9514 : q11EdgeS003G030082E2AtanSeries.lo = N3.frac (112864913748847775261670402714493352376469395625477396839015752583428655276950619929408772749889952636293258645666517599915460503693975972751525256324633519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G030082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_42109c639e6fce61 : q11EdgeS003G030082E2AtanSeries.hi = N3.frac (112864913766013200487376441576814204068922962694031258744265420350636190902277127216966922942379975067453741181580789615223338616401379485180693174252285009) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G030082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082E2AtanSeries_exact : atser q11EdgeS003G030082E2AtanRatio = q11EdgeS003G030082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G030082E2AtanRatio q11EdgeS003G030082E2AtanDown q11EdgeS003G030082E2AtanUp q11EdgeS003G030082E2AtanH0 q11EdgeS003G030082E2AtanP6 q11EdgeS003G030082E2AtanSeries
    q11EdgeS003G030082E2AtanDown_exact q11EdgeS003G030082E2AtanUp_exact q11EdgeS003G030082E2AtanH0_exact q11EdgeS003G030082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082E2AtanDown = N3.frac (3287604521) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G030082E2AtanUp = N3.frac (6575209043) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G030082E2AtanH0 = N3.frac (8737684736635589327730443194741816521403788023206834330688951122349458291100473576561127090207945131806528600663080979157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2d63fbd4d41fe742
  have hBridge7 : q11EdgeS003G030082E2AtanP6 = N3.frac (1594244135283445338100570240218403883370572820588654622621943451831203603738592030224389933772518999450100943020641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cf7aa95a078dbd17
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (3287604521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3287604521 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G030082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (3287604521 : Int) * (8737684736635589327730443194741816521403788023206834330688951122349458291100473576561127090207945131806528600663080979157 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (28726051843235857803345955716366879423519586771620441463671004754584103219722850995543401054623215245447084324855748624865659968797 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanH0) = N3.frac (28726051843235857803345955716366879423519586771620441463671004754584103219722850995543401054623215245447084324855748624865659968797) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3287604521 : Int) * (1594244135283445338100570240218403883370572820588654622621943451831203603738592030224389933772518999450100943020641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (5241244226735590509995808274420080634373051923326982818639450166046610696522487660740272990737424048150548374181022747917961 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanP6) = N3.frac (5241244226735590509995808274420080634373051923326982818639450166046610696522487660740272990737424048150548374181022747917961) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5241244226735590509995808274420080634373051923326982818639450166046610696522487660740272990737424048150548374181022747917961 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (5241244226735590509995808274420080634373051923326982818639450166046610696522487660740272990737424048150548374181022747917961 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanP6) / (13 : Rat)) = N3.frac (5241244226735590509995808274420080634373051923326982818639450166046610696522487660740272990737424048150548374181022747917961) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((28726051843235857803345955716366879423519586771620441463671004754584103219722850995543401054623215245447084324855748624865659968797 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (5241244226735590509995808274420080634373051923326982818639450166046610696522487660740272990737424048150548374181022747917961 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (112864913748847775261670402714493352376469395625477396839015752583428655276950619929408772749889952636293258645666517599915460503693975972751525256324633519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanH0) - ((q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanP6) / (13 : Rat))) = N3.frac (112864913748847775261670402714493352376469395625477396839015752583428655276950619929408772749889952636293258645666517599915460503693975972751525256324633519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((28726051843235857803345955716366879423519586771620441463671004754584103219722850995543401054623215245447084324855748624865659968797 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (5241244226735590509995808274420080634373051923326982818639450166046610696522487660740272990737424048150548374181022747917961 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (112864913748847775261670402750815174867747037859748348180746911379633905105606610862580162400592964763194098134596609425725809157377276205826012899396103249 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanH0) + ((q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanP6) / (13 : Rat))) = N3.frac (112864913748847775261670402750815174867747037859748348180746911379633905105606610862580162400592964763194098134596609425725809157377276205826012899396103249) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6575209043 : Int) * 549755813888 - (3287604521 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G030082E2AtanUp - q11EdgeS003G030082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((112864913748847775261670402750815174867747037859748348180746911379633905105606610862580162400592964763194098134596609425725809157377276205826012899396103249 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (112864913766013200487376441576814204068922962694031258744265420350636190902277127216966922942379975067453741181580789615223338616401379485180693174252285009 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanH0) + ((q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G030082E2AtanUp - q11EdgeS003G030082E2AtanDown)) = N3.frac (112864913766013200487376441576814204068922962694031258744265420350636190902277127216966922942379975067453741181580789615223338616401379485180693174252285009) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G030082E2AtanSeries.lo = N3.frac (112864913748847775261670402714493352376469395625477396839015752583428655276950619929408772749889952636293258645666517599915460503693975972751525256324633519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_88ecd7ee827d9514
  have hBridge52 : q11EdgeS003G030082E2AtanSeries.hi = N3.frac (112864913766013200487376441576814204068922962694031258744265420350636190902277127216966922942379975067453741181580789615223338616401379485180693174252285009) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_42109c639e6fce61
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (112864913748847775261670402714493352376469395625477396839015752583428655276950619929408772749889952636293258645666517599915460503693975972751525256324633519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (112864913748847775261670402714493352376469395625477396839015752583428655276950619929408772749889952636293258645666517599915460503693975972751525256324633519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanH0) - ((q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanP6) / (13 : Rat))) = q11EdgeS003G030082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (112864913766013200487376441576814204068922962694031258744265420350636190902277127216966922942379975067453741181580789615223338616401379485180693174252285009 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (112864913766013200487376441576814204068922962694031258744265420350636190902277127216966922942379975067453741181580789615223338616401379485180693174252285009 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanH0) + ((q11EdgeS003G030082E2AtanDown * q11EdgeS003G030082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G030082E2AtanUp - q11EdgeS003G030082E2AtanDown)) = q11EdgeS003G030082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2c2aa0955b19ed89 : q11EdgeS003G030082E2AtanShifted.lo = N3.frac (1169017558188234948377695994692736202084174777409643798929411762061509966083770979027534664116417840542755134655675295218383919959009304239696604700074948916243665271180927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G030082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_45801b4d19002112 : q11EdgeS003G030082E2AtanShifted.hi = N3.frac (1169017558189871970896290700607586829090791447607601272683639809795827821619844443356879615230161454624397690455487924648052553851124203328313097201050524902519448761479553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G030082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082E2AtanShifted_exact : atanS q11EdgeS003G030082E2AtanReduced = q11EdgeS003G030082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G030082E2AtanReduced q11EdgeS003G030082E2AtanRatio q11EdgeS003G030082E2AtanIndex q11EdgeS003G030082E2AtanSeries q11EdgeS003G030082E2AtanShifted
    q11EdgeS003G030082E2AtanIndex_exact q11EdgeS003G030082E2AtanRatio_exact q11EdgeS003G030082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G030082E2AtanSeries.lo = N3.frac (112864913748847775261670402714493352376469395625477396839015752583428655276950619929408772749889952636293258645666517599915460503693975972751525256324633519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_88ecd7ee827d9514
  have hBridge9 : q11EdgeS003G030082E2AtanSeries.hi = N3.frac (112864913766013200487376441576814204068922962694031258744265420350636190902277127216966922942379975067453741181580789615223338616401379485180693174252285009) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_42109c639e6fce61
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (112864913748847775261670402714493352376469395625477396839015752583428655276950619929408772749889952636293258645666517599915460503693975972751525256324633519 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1169017558188234948377695994692736202084174777409643798929411762061509966083770979027534664116417840542755134655675295218383919959009304239696604700074948916243665271180927 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS003G030082E2AtanSeries.lo) = N3.frac (1169017558188234948377695994692736202084174777409643798929411762061509966083770979027534664116417840542755134655675295218383919959009304239696604700074948916243665271180927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (112864913766013200487376441576814204068922962694031258744265420350636190902277127216966922942379975067453741181580789615223338616401379485180693174252285009 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1169017558189871970896290700607586829090791447607601272683639809795827821619844443356879615230161454624397690455487924648052553851124203328313097201050524902519448761479553 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS003G030082E2AtanSeries.hi) = N3.frac (1169017558189871970896290700607586829090791447607601272683639809795827821619844443356879615230161454624397690455487924648052553851124203328313097201050524902519448761479553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G030082E2AtanShifted.lo = N3.frac (1169017558188234948377695994692736202084174777409643798929411762061509966083770979027534664116417840542755134655675295218383919959009304239696604700074948916243665271180927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2c2aa0955b19ed89
  have hBridge21 : q11EdgeS003G030082E2AtanShifted.hi = N3.frac (1169017558189871970896290700607586829090791447607601272683639809795827821619844443356879615230161454624397690455487924648052553851124203328313097201050524902519448761479553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_45801b4d19002112
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1169017558188234948377695994692736202084174777409643798929411762061509966083770979027534664116417840542755134655675295218383919959009304239696604700074948916243665271180927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1169017558188234948377695994692736202084174777409643798929411762061509966083770979027534664116417840542755134655675295218383919959009304239696604700074948916243665271180927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS003G030082E2AtanSeries.lo) = q11EdgeS003G030082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1169017558189871970896290700607586829090791447607601272683639809795827821619844443356879615230161454624397690455487924648052553851124203328313097201050524902519448761479553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1169017558189871970896290700607586829090791447607601272683639809795827821619844443356879615230161454624397690455487924648052553851124203328313097201050524902519448761479553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS003G030082E2AtanSeries.hi) = q11EdgeS003G030082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G030082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7ef2f9d15af828ca : q11EdgeS003G030082E2AtanPositive.lo = N3.frac (1169017558188234948377695994692736202084174777409643798929411762061509966083770979027534664116417840542755134655675295218383919959009304239696604700074948916243665271180927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G030082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_738e3cf039928b19 : q11EdgeS003G030082E2AtanPositive.hi = N3.frac (1169017558189871970896290700607586829090791447607601272683639809795827821619844443356879615230161454624397690455487924648052553851124203328313097201050524902519448761479553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G030082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082E2AtanPositive_exact : atanP q11EdgeS003G030082E2AtanMagnitude = q11EdgeS003G030082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G030082E2AtanMagnitude q11EdgeS003G030082E2AtanReduced q11EdgeS003G030082E2AtanShifted q11EdgeS003G030082E2AtanPositive
    q11EdgeS003G030082E2AtanReduced_exact q11EdgeS003G030082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082E2AtanMagnitude = N3.frac (100493950534587481) (132335790234375000) := rfl
  have hInt5 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (100493950534587481 : Int) * 1 ≤ (1 : Int) * 132335790234375000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31841839699787519 rfl
  have hBridge8 : q11EdgeS003G030082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082E2AtanShifted.lo = N3.frac (1169017558188234948377695994692736202084174777409643798929411762061509966083770979027534664116417840542755134655675295218383919959009304239696604700074948916243665271180927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2c2aa0955b19ed89
  have hBridge10 : q11EdgeS003G030082E2AtanShifted.hi = N3.frac (1169017558189871970896290700607586829090791447607601272683639809795827821619844443356879615230161454624397690455487924648052553851124203328313097201050524902519448761479553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_45801b4d19002112
  have hBridge11 : q11EdgeS003G030082E2AtanPositive.lo = N3.frac (1169017558188234948377695994692736202084174777409643798929411762061509966083770979027534664116417840542755134655675295218383919959009304239696604700074948916243665271180927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7ef2f9d15af828ca
  have hBridge12 : q11EdgeS003G030082E2AtanPositive.hi = N3.frac (1169017558189871970896290700607586829090791447607601272683639809795827821619844443356879615230161454624397690455487924648052553851124203328313097201050524902519448761479553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_738e3cf039928b19
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (1169017558188234948377695994692736202084174777409643798929411762061509966083770979027534664116417840542755134655675295218383919959009304239696604700074948916243665271180927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1169017558188234948377695994692736202084174777409643798929411762061509966083770979027534664116417840542755134655675295218383919959009304239696604700074948916243665271180927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS003G030082E2AtanShifted.lo = q11EdgeS003G030082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (1169017558189871970896290700607586829090791447607601272683639809795827821619844443356879615230161454624397690455487924648052553851124203328313097201050524902519448761479553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1169017558189871970896290700607586829090791447607601272683639809795827821619844443356879615230161454624397690455487924648052553851124203328313097201050524902519448761479553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS003G030082E2AtanShifted.hi = q11EdgeS003G030082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS003G030082E2AtanValue_exact : atanI q11EdgeS003G030082E2AtanArgument = q11EdgeS003G030082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G030082E2AtanArgument q11EdgeS003G030082E2AtanMagnitude q11EdgeS003G030082E2AtanPositive q11EdgeS003G030082E2AtanValue
    q11EdgeS003G030082E2AtanMagnitude_exact q11EdgeS003G030082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082E2AtanArgument = N3.frac (100493950534587481) (132335790234375000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt7 : (0 : Int) * 132335790234375000 ≤ (100493950534587481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100493950534587481 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G030082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082E2AtanPositive.lo = N3.frac (1169017558188234948377695994692736202084174777409643798929411762061509966083770979027534664116417840542755134655675295218383919959009304239696604700074948916243665271180927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7ef2f9d15af828ca
  have hBridge10 : q11EdgeS003G030082E2AtanPositive.hi = N3.frac (1169017558189871970896290700607586829090791447607601272683639809795827821619844443356879615230161454624397690455487924648052553851124203328313097201050524902519448761479553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_738e3cf039928b19
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (714112082268 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1169017558188234948377695994692736202084174777409643798929411762061509966083770979027534664116417840542755134655675295218383919959009304239696604700074948916243665271180927 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 343222602137723219322255522213073397914622306129106635962454807274805719585534821127276121221392812222520697945839006166378153037691495055555524610351489764621507574628352 rfl
  have hInt13 : (1169017558188234948377695994692736202084174777409643798929411762061509966083770979027534664116417840542755134655675295218383919959009304239696604700074948916243665271180927 : Int) * 1099511627776 < ((714112082268 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1456702690009270317478820282152151257988681416576091770315314475878152616096210361059209490458543134540927674692417138836187658987569827333204039907024510235378492425371647 rfl
  have hBridge14 : (rdn q11EdgeS003G030082E2AtanPositive.lo) = N3.frac (714112082268) 1099511627776 := root129_rdn_cert (714112082268 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((714112082270 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1169017558189871970896290700607586829090791447607601272683639809795827821619844443356879615230161454624397690455487924648052553851124203328313097201050524902519448761479553 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 343222604116762010974607869787170113824488701359986756359139641571595236181329001820175753573418752703966105325225020173267409159128714214148780782238831232610485170864127 rfl
  have hInt17 : (1169017558189871970896290700607586829090791447607601272683639809795827821619844443356879615230161454624397690455487924648052553851124203328313097201050524902519448761479553 : Int) * 1099511627776 ≤ (714112082270 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1456702688030231525826467934578054542078815021345211649918629641581363099500416180366309858106517194059482267313031124829298402866132608174610783735137168767389514829135872 rfl
  have hBridge18 : (rup q11EdgeS003G030082E2AtanPositive.hi) = N3.frac (714112082270) 1099511627776 := root129_rup_cert (714112082270 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G030082E2AtanValue.lo = N3.frac (178528020567) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G030082E2AtanValue.hi = N3.frac (357056041135) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (714112082268 : Int) * 274877906944 = (178528020567 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G030082E2AtanPositive.lo) = q11EdgeS003G030082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (714112082270 : Int) * 549755813888 = (357056041135 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G030082E2AtanPositive.hi) = q11EdgeS003G030082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G030082E2 : EV := ⟨⟨((-8605608497 : Rat) / 34359738368), ((-137689735951 : Rat) / 549755813888)⟩, ⟨((-353558213357 : Rat) / 549755813888), ((-707116426713 : Rat) / 1099511627776)⟩, ⟨((178528020567 : Rat) / 274877906944), ((357056041135 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G030082E2AtU_exact : edge q11EdgeS003G030082E2U q11EdgeS003G030082Y = q11EdgeS003G030082E2 := by
  refine q11Edge082_exact q11EdgeS003G030082E2U q11EdgeS003G030082Y q11EdgeS003G030082E2LogArgument q11EdgeS003G030082E2AtanArgument q11EdgeS003G030082E2LogValue q11EdgeS003G030082E2AtanValue q11EdgeS003G030082E2
    q11EdgeS003G030082E2LogArgument_exact q11EdgeS003G030082E2AtanArgument_exact q11EdgeS003G030082E2LogValue_exact q11EdgeS003G030082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082E2U = N3.frac (100493950534587481) (316118710728845000) := rfl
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
  have hInt18 : (0 : Int) * 316118710728845000 ≤ (100493950534587481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100493950534587481 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G030082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63223742145769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63223742145768 rfl
  have hInt22 : (0 : Int) * 63223742145769 ≤ (26467158046875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26467158046875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G030082E2LogValue.lo = N3.frac (-353558213357) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G030082E2LogValue.hi = N3.frac (-707116426713) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-353558213357 : Int) * (549755813888 : Int) = (-353558213357 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082E2LogValue.lo) = N3.frac (-353558213357) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-707116426713 : Int) * (1099511627776 : Int) = (-707116426713 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082E2LogValue.hi) = N3.frac (-707116426713) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G030082E2AtanValue.lo = N3.frac (178528020567) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G030082E2AtanValue.hi = N3.frac (357056041135) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-353558213357 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-903314027245 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082E2LogValue.lo) - (1 : Rat)) = N3.frac (-903314027245) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (34757619820392284130639872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (100493950534587481 : Int) * (-903314027245 : Int) * (34757619820392284130639872000 : Int) = (-18155519034231607625373983969 : Int) * 316118710728845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082E2LogValue.lo) - (1 : Rat))) = N3.frac (-18155519034231607625373983969) (34757619820392284130639872000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (17378809910196142065319936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26467158046875 : Int) * (178528020567 : Int) * (17378809910196142065319936 : Int) = (4725129336142539550078125 : Int) * 63223742145769 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G030082Y * q11EdgeS003G030082E2AtanValue.lo) = N3.frac (4725129336142539550078125) (17378809910196142065319936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (34757619820392284130639872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (17378809910196142065319936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (34757619820392284130639872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-18155519034231607625373983969 : Int) * 17378809910196142065319936 + (4725129336142539550078125 : Int) * 34757619820392284130639872000) * (34757619820392284130639872000 : Int) = (-8705260361946528525217733969 : Int) * 34757619820392284130639872000 * 17378809910196142065319936 := rfl
  have hBridge57 : ((q11EdgeS003G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082E2AtanValue.lo)) = N3.frac (-8705260361946528525217733969) (34757619820392284130639872000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-707116426713 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1806628054489 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082E2LogValue.hi) - (1 : Rat)) = N3.frac (-1806628054489) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (100493950534587481 : Int) * (-1806628054489 : Int) * (347576198203922841306398720000 : Int) = (-181555190342215582303205252209 : Int) * 316118710728845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082E2LogValue.hi) - (1 : Rat))) = N3.frac (-181555190342215582303205252209) (347576198203922841306398720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (34757619820392284130639872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26467158046875 : Int) * (357056041135 : Int) * (34757619820392284130639872 : Int) = (9450258672311546258203125 : Int) * 63223742145769 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G030082Y * q11EdgeS003G030082E2AtanValue.hi) = N3.frac (9450258672311546258203125) (34757619820392284130639872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (34757619820392284130639872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-181555190342215582303205252209 : Int) * 34757619820392284130639872 + (9450258672311546258203125 : Int) * 347576198203922841306398720000) * (347576198203922841306398720000 : Int) = (-87052603619100119721174002209 : Int) * 347576198203922841306398720000 * 34757619820392284130639872 := rfl
  have hBridge77 : ((q11EdgeS003G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082E2AtanValue.hi)) = N3.frac (-87052603619100119721174002209) (347576198203922841306398720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (34757619820392284130639872000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-275379471904 : Int) * 34757619820392284130639872000 ≤ (-8705260361946528525217733969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1912027377360355888837165056 rfl
  have hInt80 : (-8705260361946528525217733969 : Int) * 1099511627776 < ((-275379471904 : Int)+1) * 34757619820392284130639872000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32845592443031928241802706943 rfl
  have hBridge81 : (rdn ((q11EdgeS003G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082E2AtanValue.lo))) = N3.frac (-275379471904) 1099511627776 := root129_rdn_cert (-275379471904 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (347576198203922841306398720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-275379471902 : Int)-1) * 347576198203922841306398720000 < (-87052603619100119721174002209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73047822970847705804954402815 rfl
  have hInt84 : (-87052603619100119721174002209 : Int) * 1099511627776 ≤ (-275379471902 : Int) * 347576198203922841306398720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 274528375233075135501444317184 rfl
  have hBridge85 : (rup ((q11EdgeS003G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082E2AtanValue.hi))) = N3.frac (-275379471902) 1099511627776 := root129_rup_cert (-275379471902 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G030082E2.g.lo = N3.frac (-8605608497) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-275379471904 : Int) * 34359738368 = (-8605608497 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082E2AtanValue.lo))) = q11EdgeS003G030082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G030082E2.g.hi = N3.frac (-137689735951) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-275379471902 : Int) * 549755813888 = (-137689735951 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082E2AtanValue.hi))) = q11EdgeS003G030082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G030082E2.l.lo = N3.frac (-353558213357) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-353558213357 : Int) * 549755813888 = (-353558213357 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082E2LogValue.lo) = q11EdgeS003G030082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G030082E2.l.hi = N3.frac (-707116426713) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-707116426713 : Int) * 1099511627776 = (-707116426713 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082E2LogValue.hi) = q11EdgeS003G030082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G030082E2.a.lo = N3.frac (178528020567) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (178528020567 : Int) * 274877906944 = (178528020567 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G030082E2AtanValue.lo = q11EdgeS003G030082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G030082E2.a.hi = N3.frac (357056041135) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (357056041135 : Int) * 549755813888 = (357056041135 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G030082E2AtanValue.hi = q11EdgeS003G030082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G030082E2_exact : edge (q11EdgeS003G030082X - 2) q11EdgeS003G030082Y = q11EdgeS003G030082E2 := by
  rw [q11EdgeS003G030082E2U_exact]
  exact q11EdgeS003G030082E2AtU_exact

end Li2Lean.P0.Q11Data
end
