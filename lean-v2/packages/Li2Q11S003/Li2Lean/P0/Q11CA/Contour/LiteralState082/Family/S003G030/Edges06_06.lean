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
def q11EdgeS003G030082P06U : Rat := ((416612661263432481 : Rat) / 316118710728845000)
def q11EdgeS003G030082P06LogArgument : Rat := ((191078870901956036493312194670815361 : Rat) / 99931039272867182911115034025000000)
def q11EdgeS003G030082P06AtanArgument : Rat := ((138870887087810827 : Rat) / 44111930078125000)
theorem q11EdgeS003G030082P06U_exact : q11EdgeS003G030082X - pinnedEdge 6 = q11EdgeS003G030082P06U := by
  have hBridge1 : q11EdgeS003G030082X = N3.frac (732731371992277481) (316118710728845000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((732731371992277481 : Int) * 32 - (32 : Int) * 316118710728845000) * (316118710728845000 : Int) = (416612661263432481 : Int) * 316118710728845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G030082X - pinnedEdge 6) = N3.frac (416612661263432481) (316118710728845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G030082P06U = N3.frac (416612661263432481) (316118710728845000) := rfl
  have hInt9 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (416612661263432481 : Int) * 316118710728845000 = (416612661263432481 : Int) * 316118710728845000 := rfl
  have hBridge12 : (q11EdgeS003G030082X - pinnedEdge 6) = q11EdgeS003G030082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G030082P06LogArgument_exact : q11EdgeS003G030082P06U ^ 2 + q11EdgeS003G030082Y ^ 2 = q11EdgeS003G030082P06LogArgument := by
  have hBridge1 : q11EdgeS003G030082P06U = N3.frac (416612661263432481) (316118710728845000) := rfl
  have hInt2 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (416612661263432481 : Int) * (416612661263432481 : Int) * (99931039272867182911115034025000000 : Int) = (173566109524999534875880554045815361 : Int) * 316118710728845000 * 316118710728845000 := rfl
  have hBridge6 : (q11EdgeS003G030082P06U * q11EdgeS003G030082P06U) = N3.frac (173566109524999534875880554045815361) (99931039272867182911115034025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P06U ^ 2) = (q11EdgeS003G030082P06U * q11EdgeS003G030082P06U) := pow_two q11EdgeS003G030082P06U
  have hBridge8 : (q11EdgeS003G030082P06U ^ 2) = N3.frac (173566109524999534875880554045815361) (99931039272867182911115034025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((173566109524999534875880554045815361 : Int) * 3997241570914687316444601361 + (700510455078260064697265625 : Int) * 99931039272867182911115034025000000) * (99931039272867182911115034025000000 : Int) = (191078870901956036493312194670815361 : Int) * 99931039272867182911115034025000000 * 3997241570914687316444601361 := rfl
  have hBridge21 : ((q11EdgeS003G030082P06U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = N3.frac (191078870901956036493312194670815361) (99931039272867182911115034025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G030082P06LogArgument = N3.frac (191078870901956036493312194670815361) (99931039272867182911115034025000000) := rfl
  have hInt23 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (191078870901956036493312194670815361 : Int) * 99931039272867182911115034025000000 = (191078870901956036493312194670815361 : Int) * 99931039272867182911115034025000000 := rfl
  have hBridge26 : ((q11EdgeS003G030082P06U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = q11EdgeS003G030082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G030082P06AtanArgument_exact : q11EdgeS003G030082P06U / q11EdgeS003G030082Y = q11EdgeS003G030082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G030082P06U = N3.frac (416612661263432481) (316118710728845000) := rfl
  have hBridge2 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44111930078125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26467158046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (416612661263432481 : Int) * 63223742145769 * (44111930078125000 : Int) = (138870887087810827 : Int) * 316118710728845000 * (26467158046875 : Int) := rfl
  have hBridge8 : (q11EdgeS003G030082P06U / q11EdgeS003G030082Y) = N3.frac (138870887087810827) (44111930078125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G030082P06AtanArgument = N3.frac (138870887087810827) (44111930078125000) := rfl
  have hInt10 : (44111930078125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (44111930078125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (138870887087810827 : Int) * 44111930078125000 = (138870887087810827 : Int) * 44111930078125000 := rfl
  have hBridge13 : (q11EdgeS003G030082P06U / q11EdgeS003G030082Y) = q11EdgeS003G030082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G030082P06LogK : Int := 1
def q11EdgeS003G030082P06LogDown : Rat := ((525596055809 : Rat) / 549755813888)
def q11EdgeS003G030082P06LogUp : Rat := ((1051192111619 : Rat) / 1099511627776)
def q11EdgeS003G030082P06LogY : Rat := ((-24159758079 : Rat) / 1075351869697)
theorem q11EdgeS003G030082P06LogK_exact : logRed q11EdgeS003G030082P06LogArgument = q11EdgeS003G030082P06LogK := by
  have hBridge1 : q11EdgeS003G030082P06LogArgument = N3.frac (191078870901956036493312194670815361) (99931039272867182911115034025000000) := rfl
  have hInt2 : (99931039272867182911115034025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-42630355799303179834087661387981759 : Int) * 191078870901956036493312194670815361 + (81513815042361963855859216835478589 : Int) * 99931039272867182911115034025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G030082P06LogArgument.num = (191078870901956036493312194670815361 : Int) ∧ q11EdgeS003G030082P06LogArgument.den = (99931039272867182911115034025000000 : Nat) := N3.canonical hInt2 (-42630355799303179834087661387981759) (81513815042361963855859216835478589) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 117 ≤ 191078870901956036493312194670815361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (191078870901956036493312194670815361 : Nat) < 2 ^ (117 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 191078870901956036493312194670815361 = 117 := N3.log2 hInt5 hInt6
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
  have hInt21 : (191078870901956036493312194670815361 : Int) * 1 * (199862078545734365822230068050000000 : Int) = (191078870901956036493312194670815361 : Int) * 99931039272867182911115034025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G030082P06LogArgument / pow2z (1 : Int)) = N3.frac (191078870901956036493312194670815361) (199862078545734365822230068050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (191078870901956036493312194670815361 : Int) * 3 ≤ (4 : Int) * 199862078545734365822230068050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226211701477069353808983688187553917 rfl
  have hBridge42 : (q11EdgeS003G030082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (199862078545734365822230068050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199862078545734365822230068049999999 rfl
  have hInt45 : (2 : Int) * 199862078545734365822230068050000000 ≤ (191078870901956036493312194670815361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173512455614399377835476447912446083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G030082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (117 : Int) - 116 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G030082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G030082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 191078870901956036493312194670815361 : Int) - (Nat.log2 99931039272867182911115034025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G030082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G030082P06LogDown_exact : rdn (q11EdgeS003G030082P06LogArgument / pow2z q11EdgeS003G030082P06LogK) = q11EdgeS003G030082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G030082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G030082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G030082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P06LogArgument = N3.frac (191078870901956036493312194670815361) (99931039272867182911115034025000000) := rfl
  have hInt10 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (199862078545734365822230068050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (191078870901956036493312194670815361 : Int) * 1 * (199862078545734365822230068050000000 : Int) = (191078870901956036493312194670815361 : Int) * 99931039272867182911115034025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P06LogArgument / pow2z q11EdgeS003G030082P06LogK) = N3.frac (191078870901956036493312194670815361) (199862078545734365822230068050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (199862078545734365822230068050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1051192111618 : Int) * 199862078545734365822230068050000000 ≤ (191078870901956036493312194670815361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156760391970836060967854449355067136 rfl
  have hInt18 : (191078870901956036493312194670815361 : Int) * 1099511627776 < ((1051192111618 : Int)+1) * 199862078545734365822230068050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43101686574898304854375618694932863 rfl
  have hBridge19 : (rdn (q11EdgeS003G030082P06LogArgument / pow2z q11EdgeS003G030082P06LogK)) = N3.frac (1051192111618) 1099511627776 := root129_rdn_cert (1051192111618 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G030082P06LogDown = N3.frac (525596055809) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1051192111618 : Int) * 549755813888 = (525596055809 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G030082P06LogArgument / pow2z q11EdgeS003G030082P06LogK)) = q11EdgeS003G030082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G030082P06LogUp_exact : rup (q11EdgeS003G030082P06LogArgument / pow2z q11EdgeS003G030082P06LogK) = q11EdgeS003G030082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G030082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G030082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G030082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P06LogArgument = N3.frac (191078870901956036493312194670815361) (99931039272867182911115034025000000) := rfl
  have hInt10 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (199862078545734365822230068050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (191078870901956036493312194670815361 : Int) * 1 * (199862078545734365822230068050000000 : Int) = (191078870901956036493312194670815361 : Int) * 99931039272867182911115034025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P06LogArgument / pow2z q11EdgeS003G030082P06LogK) = N3.frac (191078870901956036493312194670815361) (199862078545734365822230068050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (199862078545734365822230068050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1051192111619 : Int)-1) * 199862078545734365822230068050000000 < (191078870901956036493312194670815361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156760391970836060967854449355067135 rfl
  have hInt18 : (191078870901956036493312194670815361 : Int) * 1099511627776 ≤ (1051192111619 : Int) * 199862078545734365822230068050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43101686574898304854375618694932864 rfl
  have hBridge19 : (rup (q11EdgeS003G030082P06LogArgument / pow2z q11EdgeS003G030082P06LogK)) = N3.frac (1051192111619) 1099511627776 := root129_rup_cert (1051192111619 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G030082P06LogUp = N3.frac (1051192111619) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1051192111619 : Int) * 1099511627776 = (1051192111619 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G030082P06LogArgument / pow2z q11EdgeS003G030082P06LogK)) = q11EdgeS003G030082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G030082P06LogY_exact : logCoordinate q11EdgeS003G030082P06LogDown = q11EdgeS003G030082P06LogY := by
  have hBridge1 : q11EdgeS003G030082P06LogDown = N3.frac (525596055809) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((525596055809 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-24159758079 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G030082P06LogDown - (1 : Rat)) = N3.frac (-24159758079) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((525596055809 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1075351869697 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G030082P06LogDown + (1 : Rat)) = N3.frac (1075351869697) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-24159758079 : Int) * 549755813888 * (1075351869697 : Int) = (-24159758079 : Int) * 549755813888 * (1075351869697 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G030082P06LogDown - (1 : Rat)) / (q11EdgeS003G030082P06LogDown + (1 : Rat))) = N3.frac (-24159758079) (1075351869697) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G030082P06LogDown = ((q11EdgeS003G030082P06LogDown - (1 : Rat)) / (q11EdgeS003G030082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G030082P06LogDown = N3.frac (-24159758079) (1075351869697) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G030082P06LogY = N3.frac (-24159758079) (1075351869697) := rfl
  have hInt23 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-24159758079 : Int) * 1075351869697 = (-24159758079 : Int) * 1075351869697 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G030082P06LogDown = q11EdgeS003G030082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G030082P06LogH0 : Rat := ((113747463844560553583318700803441976378637108732935592544276182977490585598077689384815413162397830280526789483547600049044 : Rat) / 113728322920094182511536814978827591495369519421111714681364419676920281990568879924202172045009037115187337327540198192695)
def q11EdgeS003G030082P06LogH1 : Rat := ((98378229363810589222725035106350368427334024795196434756759287046260664179625823555468107852306967 : Rat) / 295045299820023760236439394482446318334961144835029789896032980382647882096364911307498210674534565)
def q11EdgeS003G030082P06LogH2 : Rat := ((17015819385591461660508558837701684930604294896280066437785364459249066144 : Rat) / 85048421351616348054306824850808586534953145200074767069004439768833047095)
def q11EdgeS003G030082P06LogH3 : Rat := ((2102168673855570450191342768608717301212897310545 : Rat) / 14709403563753044215636330047631765349840028257291)
def q11EdgeS003G030082P06LogH4 : Rat := ((12725451325463092587522068 : Rat) / 114481782722422533020309091)
def q11EdgeS003G030082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082P06LogP1 : Rat := ((583693910435805770241 : Rat) / 1156381643660833666871809)
def q11EdgeS003G030082P06LogP2 : Rat := ((340698581079842448254988533995351281198081 : Rat) / 1337218505795731292330575458875615031803638932481)
def q11EdgeS003G030082P06LogP3 : Rat := ((198863687070423668353443462093606975574484861602605871496107521 : Rat) / 1546334933665751782805578633651065209726420821819541219436444359433328129)
def q11EdgeS003G030082P06LogP4 : Rat := ((116075523149817978654455855950323405798695639536802735900038486193007315222758082561 : Rat) / 1788153332242568243857208451408765565666431180818362363006260487167562921796150977621201276815361)
def q11EdgeS003G030082P06LogP5 : Rat := ((67752576013199154521549328108495865584320965638337936797655241941869829337861382992934474172904874867201 : Rat) / 2067787689456257863846123908705956209006718534929303903297534903216732399828525089530948582636527947548860678682549058049)
def q11EdgeS003G030082P06LogP6 : Rat := ((39546766035243389686621465100314638770745811445356118193737025786198913074496811199499324642702168847062412849834254392765441 : Rat) / 2391151727075064966361815413294909279359472373818504341226935757694011983090631832056658684387571061902056796362959265016466618183921889382640641)
theorem q11EdgeS003G030082P06LogH6_exact : hsum (q11EdgeS003G030082P06LogY ^ 2) 6 0 = q11EdgeS003G030082P06LogH6 := by
  have hBridge1 : q11EdgeS003G030082P06LogY = N3.frac (-24159758079) (1075351869697) := rfl
  have hInt2 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24159758079 : Int) * (-24159758079 : Int) * (1156381643660833666871809 : Int) = (583693910435805770241 : Int) * 1075351869697 * 1075351869697 := rfl
  have hBridge6 : (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogY) = N3.frac (583693910435805770241) (1156381643660833666871809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P06LogY ^ 2) = (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogY) := pow_two q11EdgeS003G030082P06LogY
  have hBridge8 : (q11EdgeS003G030082P06LogY ^ 2) = N3.frac (583693910435805770241) (1156381643660833666871809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G030082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G030082P06LogH5_exact : hsum (q11EdgeS003G030082P06LogY ^ 2) 5 1 = q11EdgeS003G030082P06LogH5 := by
  have hBridge1 : q11EdgeS003G030082P06LogY = N3.frac (-24159758079) (1075351869697) := rfl
  have hInt2 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24159758079 : Int) * (-24159758079 : Int) * (1156381643660833666871809 : Int) = (583693910435805770241 : Int) * 1075351869697 * 1075351869697 := rfl
  have hBridge6 : (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogY) = N3.frac (583693910435805770241) (1156381643660833666871809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P06LogY ^ 2) = (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogY) := pow_two q11EdgeS003G030082P06LogY
  have hBridge8 : (q11EdgeS003G030082P06LogY ^ 2) = N3.frac (583693910435805770241) (1156381643660833666871809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (583693910435805770241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1156381643660833666871809 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G030082P06LogY ^ 2) * q11EdgeS003G030082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082P06LogY ^ 2) * q11EdgeS003G030082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082P06LogY ^ 2) * q11EdgeS003G030082P06LogH6)) = q11EdgeS003G030082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P06LogY ^ 2) 5 0 q11EdgeS003G030082P06LogH6 q11EdgeS003G030082P06LogH5 q11EdgeS003G030082P06LogH6_exact hBridge32
theorem q11EdgeS003G030082P06LogH4_exact : hsum (q11EdgeS003G030082P06LogY ^ 2) 4 2 = q11EdgeS003G030082P06LogH4 := by
  have hBridge1 : q11EdgeS003G030082P06LogY = N3.frac (-24159758079) (1075351869697) := rfl
  have hInt2 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24159758079 : Int) * (-24159758079 : Int) * (1156381643660833666871809 : Int) = (583693910435805770241 : Int) * 1075351869697 * 1075351869697 := rfl
  have hBridge6 : (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogY) = N3.frac (583693910435805770241) (1156381643660833666871809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P06LogY ^ 2) = (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogY) := pow_two q11EdgeS003G030082P06LogY
  have hBridge8 : (q11EdgeS003G030082P06LogY ^ 2) = N3.frac (583693910435805770241) (1156381643660833666871809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P06LogH4 = N3.frac (12725451325463092587522068) (114481782722422533020309091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12720198080269170335589899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (583693910435805770241 : Int) * (1 : Int) * (12720198080269170335589899 : Int) = (583693910435805770241 : Int) * 1156381643660833666871809 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G030082P06LogY ^ 2) * q11EdgeS003G030082P06LogH5) = N3.frac (583693910435805770241) (12720198080269170335589899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12720198080269170335589899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (114481782722422533020309091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12720198080269170335589899 + (583693910435805770241 : Int) * 9) * (114481782722422533020309091 : Int) = (12725451325463092587522068 : Int) * 9 * 12720198080269170335589899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082P06LogY ^ 2) * q11EdgeS003G030082P06LogH5)) = N3.frac (12725451325463092587522068) (114481782722422533020309091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114481782722422533020309091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114481782722422533020309091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12725451325463092587522068 : Int) * 114481782722422533020309091 = (12725451325463092587522068 : Int) * 114481782722422533020309091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082P06LogY ^ 2) * q11EdgeS003G030082P06LogH5)) = q11EdgeS003G030082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P06LogY ^ 2) 4 1 q11EdgeS003G030082P06LogH5 q11EdgeS003G030082P06LogH4 q11EdgeS003G030082P06LogH5_exact hBridge32
theorem q11EdgeS003G030082P06LogH3_exact : hsum (q11EdgeS003G030082P06LogY ^ 2) 3 3 = q11EdgeS003G030082P06LogH3 := by
  have hBridge1 : q11EdgeS003G030082P06LogY = N3.frac (-24159758079) (1075351869697) := rfl
  have hInt2 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24159758079 : Int) * (-24159758079 : Int) * (1156381643660833666871809 : Int) = (583693910435805770241 : Int) * 1075351869697 * 1075351869697 := rfl
  have hBridge6 : (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogY) = N3.frac (583693910435805770241) (1156381643660833666871809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P06LogY ^ 2) = (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogY) := pow_two q11EdgeS003G030082P06LogY
  have hBridge8 : (q11EdgeS003G030082P06LogY ^ 2) = N3.frac (583693910435805770241) (1156381643660833666871809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P06LogH3 = N3.frac (2102168673855570450191342768608717301212897310545) (14709403563753044215636330047631765349840028257291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P06LogH4 = N3.frac (12725451325463092587522068) (114481782722422533020309091) := rfl
  have hInt19 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (114481782722422533020309091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14709403563753044215636330047631765349840028257291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (583693910435805770241 : Int) * (12725451325463092587522068 : Int) * (14709403563753044215636330047631765349840028257291 : Int) = (825307605135562243295618947036536950036130932 : Int) * 1156381643660833666871809 * 114481782722422533020309091 := rfl
  have hBridge23 : ((q11EdgeS003G030082P06LogY ^ 2) * q11EdgeS003G030082P06LogH4) = N3.frac (825307605135562243295618947036536950036130932) (14709403563753044215636330047631765349840028257291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14709403563753044215636330047631765349840028257291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14709403563753044215636330047631765349840028257291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14709403563753044215636330047631765349840028257291 + (825307605135562243295618947036536950036130932 : Int) * 7) * (14709403563753044215636330047631765349840028257291 : Int) = (2102168673855570450191342768608717301212897310545 : Int) * 7 * 14709403563753044215636330047631765349840028257291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082P06LogY ^ 2) * q11EdgeS003G030082P06LogH4)) = N3.frac (2102168673855570450191342768608717301212897310545) (14709403563753044215636330047631765349840028257291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14709403563753044215636330047631765349840028257291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14709403563753044215636330047631765349840028257291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2102168673855570450191342768608717301212897310545 : Int) * 14709403563753044215636330047631765349840028257291 = (2102168673855570450191342768608717301212897310545 : Int) * 14709403563753044215636330047631765349840028257291 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082P06LogY ^ 2) * q11EdgeS003G030082P06LogH4)) = q11EdgeS003G030082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P06LogY ^ 2) 3 2 q11EdgeS003G030082P06LogH4 q11EdgeS003G030082P06LogH3 q11EdgeS003G030082P06LogH4_exact hBridge32
theorem q11EdgeS003G030082P06LogH2_exact : hsum (q11EdgeS003G030082P06LogY ^ 2) 2 4 = q11EdgeS003G030082P06LogH2 := by
  have hBridge1 : q11EdgeS003G030082P06LogY = N3.frac (-24159758079) (1075351869697) := rfl
  have hInt2 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24159758079 : Int) * (-24159758079 : Int) * (1156381643660833666871809 : Int) = (583693910435805770241 : Int) * 1075351869697 * 1075351869697 := rfl
  have hBridge6 : (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogY) = N3.frac (583693910435805770241) (1156381643660833666871809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P06LogY ^ 2) = (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogY) := pow_two q11EdgeS003G030082P06LogY
  have hBridge8 : (q11EdgeS003G030082P06LogY ^ 2) = N3.frac (583693910435805770241) (1156381643660833666871809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P06LogH2 = N3.frac (17015819385591461660508558837701684930604294896280066437785364459249066144) (85048421351616348054306824850808586534953145200074767069004439768833047095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P06LogH3 = N3.frac (2102168673855570450191342768608717301212897310545) (14709403563753044215636330047631765349840028257291) := rfl
  have hInt19 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14709403563753044215636330047631765349840028257291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17009684270323269610861364970161717306990629040014953413800887953766609419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (583693910435805770241 : Int) * (2102168673855570450191342768608717301212897310545 : Int) * (17009684270323269610861364970161717306990629040014953413800887953766609419 : Int) = (1227023053638409929438773507993524722733171253022604796895301096491345 : Int) * 1156381643660833666871809 * 14709403563753044215636330047631765349840028257291 := rfl
  have hBridge23 : ((q11EdgeS003G030082P06LogY ^ 2) * q11EdgeS003G030082P06LogH3) = N3.frac (1227023053638409929438773507993524722733171253022604796895301096491345) (17009684270323269610861364970161717306990629040014953413800887953766609419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17009684270323269610861364970161717306990629040014953413800887953766609419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85048421351616348054306824850808586534953145200074767069004439768833047095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17009684270323269610861364970161717306990629040014953413800887953766609419 + (1227023053638409929438773507993524722733171253022604796895301096491345 : Int) * 5) * (85048421351616348054306824850808586534953145200074767069004439768833047095 : Int) = (17015819385591461660508558837701684930604294896280066437785364459249066144 : Int) * 5 * 17009684270323269610861364970161717306990629040014953413800887953766609419 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082P06LogY ^ 2) * q11EdgeS003G030082P06LogH3)) = N3.frac (17015819385591461660508558837701684930604294896280066437785364459249066144) (85048421351616348054306824850808586534953145200074767069004439768833047095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85048421351616348054306824850808586534953145200074767069004439768833047095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85048421351616348054306824850808586534953145200074767069004439768833047095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17015819385591461660508558837701684930604294896280066437785364459249066144 : Int) * 85048421351616348054306824850808586534953145200074767069004439768833047095 = (17015819385591461660508558837701684930604294896280066437785364459249066144 : Int) * 85048421351616348054306824850808586534953145200074767069004439768833047095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082P06LogY ^ 2) * q11EdgeS003G030082P06LogH3)) = q11EdgeS003G030082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P06LogY ^ 2) 2 3 q11EdgeS003G030082P06LogH3 q11EdgeS003G030082P06LogH2 q11EdgeS003G030082P06LogH3_exact hBridge32
theorem q11EdgeS003G030082P06LogH1_exact : hsum (q11EdgeS003G030082P06LogY ^ 2) 1 5 = q11EdgeS003G030082P06LogH1 := by
  have hBridge1 : q11EdgeS003G030082P06LogY = N3.frac (-24159758079) (1075351869697) := rfl
  have hInt2 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24159758079 : Int) * (-24159758079 : Int) * (1156381643660833666871809 : Int) = (583693910435805770241 : Int) * 1075351869697 * 1075351869697 := rfl
  have hBridge6 : (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogY) = N3.frac (583693910435805770241) (1156381643660833666871809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P06LogY ^ 2) = (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogY) := pow_two q11EdgeS003G030082P06LogY
  have hBridge8 : (q11EdgeS003G030082P06LogY ^ 2) = N3.frac (583693910435805770241) (1156381643660833666871809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P06LogH1 = N3.frac (98378229363810589222725035106350368427334024795196434756759287046260664179625823555468107852306967) (295045299820023760236439394482446318334961144835029789896032980382647882096364911307498210674534565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P06LogH2 = N3.frac (17015819385591461660508558837701684930604294896280066437785364459249066144) (85048421351616348054306824850808586534953145200074767069004439768833047095) := rfl
  have hInt19 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85048421351616348054306824850808586534953145200074767069004439768833047095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (98348433273341253412146464827482106111653714945009929965344326794215960698788303769166070224844855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (583693910435805770241 : Int) * (17015819385591461660508558837701684930604294896280066437785364459249066144 : Int) * (98348433273341253412146464827482106111653714945009929965344326794215960698788303769166070224844855 : Int) = (9932030156445270192856759622754105226769950062168263804986750681567826945839928767345875820704 : Int) * 1156381643660833666871809 * 85048421351616348054306824850808586534953145200074767069004439768833047095 := rfl
  have hBridge23 : ((q11EdgeS003G030082P06LogY ^ 2) * q11EdgeS003G030082P06LogH2) = N3.frac (9932030156445270192856759622754105226769950062168263804986750681567826945839928767345875820704) (98348433273341253412146464827482106111653714945009929965344326794215960698788303769166070224844855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98348433273341253412146464827482106111653714945009929965344326794215960698788303769166070224844855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (295045299820023760236439394482446318334961144835029789896032980382647882096364911307498210674534565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 98348433273341253412146464827482106111653714945009929965344326794215960698788303769166070224844855 + (9932030156445270192856759622754105226769950062168263804986750681567826945839928767345875820704 : Int) * 3) * (295045299820023760236439394482446318334961144835029789896032980382647882096364911307498210674534565 : Int) = (98378229363810589222725035106350368427334024795196434756759287046260664179625823555468107852306967 : Int) * 3 * 98348433273341253412146464827482106111653714945009929965344326794215960698788303769166070224844855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082P06LogY ^ 2) * q11EdgeS003G030082P06LogH2)) = N3.frac (98378229363810589222725035106350368427334024795196434756759287046260664179625823555468107852306967) (295045299820023760236439394482446318334961144835029789896032980382647882096364911307498210674534565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (295045299820023760236439394482446318334961144835029789896032980382647882096364911307498210674534565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (295045299820023760236439394482446318334961144835029789896032980382647882096364911307498210674534565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98378229363810589222725035106350368427334024795196434756759287046260664179625823555468107852306967 : Int) * 295045299820023760236439394482446318334961144835029789896032980382647882096364911307498210674534565 = (98378229363810589222725035106350368427334024795196434756759287046260664179625823555468107852306967 : Int) * 295045299820023760236439394482446318334961144835029789896032980382647882096364911307498210674534565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082P06LogY ^ 2) * q11EdgeS003G030082P06LogH2)) = q11EdgeS003G030082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P06LogY ^ 2) 1 4 q11EdgeS003G030082P06LogH2 q11EdgeS003G030082P06LogH1 q11EdgeS003G030082P06LogH2_exact hBridge32
theorem q11EdgeS003G030082P06LogH0_exact : hsum (q11EdgeS003G030082P06LogY ^ 2) 0 6 = q11EdgeS003G030082P06LogH0 := by
  have hBridge1 : q11EdgeS003G030082P06LogY = N3.frac (-24159758079) (1075351869697) := rfl
  have hInt2 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24159758079 : Int) * (-24159758079 : Int) * (1156381643660833666871809 : Int) = (583693910435805770241 : Int) * 1075351869697 * 1075351869697 := rfl
  have hBridge6 : (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogY) = N3.frac (583693910435805770241) (1156381643660833666871809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P06LogY ^ 2) = (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogY) := pow_two q11EdgeS003G030082P06LogY
  have hBridge8 : (q11EdgeS003G030082P06LogY ^ 2) = N3.frac (583693910435805770241) (1156381643660833666871809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P06LogH0 = N3.frac (113747463844560553583318700803441976378637108732935592544276182977490585598077689384815413162397830280526789483547600049044) (113728322920094182511536814978827591495369519421111714681364419676920281990568879924202172045009037115187337327540198192695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P06LogH1 = N3.frac (98378229363810589222725035106350368427334024795196434756759287046260664179625823555468107852306967) (295045299820023760236439394482446318334961144835029789896032980382647882096364911307498210674534565) := rfl
  have hInt19 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (295045299820023760236439394482446318334961144835029789896032980382647882096364911307498210674534565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (113728322920094182511536814978827591495369519421111714681364419676920281990568879924202172045009037115187337327540198192695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (583693910435805770241 : Int) * (98378229363810589222725035106350368427334024795196434756759287046260664179625823555468107852306967 : Int) * (113728322920094182511536814978827591495369519421111714681364419676920281990568879924202172045009037115187337327540198192695 : Int) = (19140924466371071781885824614384883267589311823877862911763300570303607508809460613241117388793165339452156007401856349 : Int) * 1156381643660833666871809 * 295045299820023760236439394482446318334961144835029789896032980382647882096364911307498210674534565 := rfl
  have hBridge23 : ((q11EdgeS003G030082P06LogY ^ 2) * q11EdgeS003G030082P06LogH1) = N3.frac (19140924466371071781885824614384883267589311823877862911763300570303607508809460613241117388793165339452156007401856349) (113728322920094182511536814978827591495369519421111714681364419676920281990568879924202172045009037115187337327540198192695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (113728322920094182511536814978827591495369519421111714681364419676920281990568879924202172045009037115187337327540198192695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113728322920094182511536814978827591495369519421111714681364419676920281990568879924202172045009037115187337327540198192695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 113728322920094182511536814978827591495369519421111714681364419676920281990568879924202172045009037115187337327540198192695 + (19140924466371071781885824614384883267589311823877862911763300570303607508809460613241117388793165339452156007401856349 : Int) * 1) * (113728322920094182511536814978827591495369519421111714681364419676920281990568879924202172045009037115187337327540198192695 : Int) = (113747463844560553583318700803441976378637108732935592544276182977490585598077689384815413162397830280526789483547600049044 : Int) * 1 * 113728322920094182511536814978827591495369519421111714681364419676920281990568879924202172045009037115187337327540198192695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082P06LogY ^ 2) * q11EdgeS003G030082P06LogH1)) = N3.frac (113747463844560553583318700803441976378637108732935592544276182977490585598077689384815413162397830280526789483547600049044) (113728322920094182511536814978827591495369519421111714681364419676920281990568879924202172045009037115187337327540198192695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113728322920094182511536814978827591495369519421111714681364419676920281990568879924202172045009037115187337327540198192695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113728322920094182511536814978827591495369519421111714681364419676920281990568879924202172045009037115187337327540198192695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (113747463844560553583318700803441976378637108732935592544276182977490585598077689384815413162397830280526789483547600049044 : Int) * 113728322920094182511536814978827591495369519421111714681364419676920281990568879924202172045009037115187337327540198192695 = (113747463844560553583318700803441976378637108732935592544276182977490585598077689384815413162397830280526789483547600049044 : Int) * 113728322920094182511536814978827591495369519421111714681364419676920281990568879924202172045009037115187337327540198192695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082P06LogY ^ 2) * q11EdgeS003G030082P06LogH1)) = q11EdgeS003G030082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P06LogY ^ 2) 0 5 q11EdgeS003G030082P06LogH1 q11EdgeS003G030082P06LogH0 q11EdgeS003G030082P06LogH1_exact hBridge32
theorem q11EdgeS003G030082P06LogP0_exact : (q11EdgeS003G030082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G030082P06LogP0 := by
  have hBridge1 : q11EdgeS003G030082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G030082P06LogP1_exact : (q11EdgeS003G030082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G030082P06LogP1 := by
  have hBridge1 : q11EdgeS003G030082P06LogP1 = N3.frac (583693910435805770241) (1156381643660833666871809) := rfl
  have hBridge2 : q11EdgeS003G030082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082P06LogY = N3.frac (-24159758079) (1075351869697) := rfl
  have hInt4 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-24159758079 : Int) * (-24159758079 : Int) * (1156381643660833666871809 : Int) = (583693910435805770241 : Int) * 1075351869697 * 1075351869697 := rfl
  have hBridge8 : (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogY) = N3.frac (583693910435805770241) (1156381643660833666871809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P06LogY ^ 2) = (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogY) := pow_two q11EdgeS003G030082P06LogY
  have hBridge10 : (q11EdgeS003G030082P06LogY ^ 2) = N3.frac (583693910435805770241) (1156381643660833666871809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (583693910435805770241 : Int) * (1156381643660833666871809 : Int) = (583693910435805770241 : Int) * 1 * 1156381643660833666871809 := rfl
  have hBridge15 : (q11EdgeS003G030082P06LogP0 * (q11EdgeS003G030082P06LogY ^ 2)) = N3.frac (583693910435805770241) (1156381643660833666871809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (583693910435805770241 : Int) * 1156381643660833666871809 = (583693910435805770241 : Int) * 1156381643660833666871809 := rfl
  have hBridge19 : (q11EdgeS003G030082P06LogP0 * (q11EdgeS003G030082P06LogY ^ 2)) = q11EdgeS003G030082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P06LogY ^ 2) 0 q11EdgeS003G030082P06LogP0 q11EdgeS003G030082P06LogP1 q11EdgeS003G030082P06LogP0_exact hBridge19
theorem q11EdgeS003G030082P06LogP2_exact : (q11EdgeS003G030082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G030082P06LogP2 := by
  have hBridge1 : q11EdgeS003G030082P06LogP2 = N3.frac (340698581079842448254988533995351281198081) (1337218505795731292330575458875615031803638932481) := rfl
  have hBridge2 : q11EdgeS003G030082P06LogP1 = N3.frac (583693910435805770241) (1156381643660833666871809) := rfl
  have hBridge3 : q11EdgeS003G030082P06LogY = N3.frac (-24159758079) (1075351869697) := rfl
  have hInt4 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-24159758079 : Int) * (-24159758079 : Int) * (1156381643660833666871809 : Int) = (583693910435805770241 : Int) * 1075351869697 * 1075351869697 := rfl
  have hBridge8 : (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogY) = N3.frac (583693910435805770241) (1156381643660833666871809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P06LogY ^ 2) = (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogY) := pow_two q11EdgeS003G030082P06LogY
  have hBridge10 : (q11EdgeS003G030082P06LogY ^ 2) = N3.frac (583693910435805770241) (1156381643660833666871809) := hBridge9.trans hBridge8
  have hInt11 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1337218505795731292330575458875615031803638932481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (583693910435805770241 : Int) * (583693910435805770241 : Int) * (1337218505795731292330575458875615031803638932481 : Int) = (340698581079842448254988533995351281198081 : Int) * 1156381643660833666871809 * 1156381643660833666871809 := rfl
  have hBridge15 : (q11EdgeS003G030082P06LogP1 * (q11EdgeS003G030082P06LogY ^ 2)) = N3.frac (340698581079842448254988533995351281198081) (1337218505795731292330575458875615031803638932481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1337218505795731292330575458875615031803638932481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1337218505795731292330575458875615031803638932481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (340698581079842448254988533995351281198081 : Int) * 1337218505795731292330575458875615031803638932481 = (340698581079842448254988533995351281198081 : Int) * 1337218505795731292330575458875615031803638932481 := rfl
  have hBridge19 : (q11EdgeS003G030082P06LogP1 * (q11EdgeS003G030082P06LogY ^ 2)) = q11EdgeS003G030082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P06LogY ^ 2) 1 q11EdgeS003G030082P06LogP1 q11EdgeS003G030082P06LogP2 q11EdgeS003G030082P06LogP1_exact hBridge19
theorem q11EdgeS003G030082P06LogP3_exact : (q11EdgeS003G030082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G030082P06LogP3 := by
  have hBridge1 : q11EdgeS003G030082P06LogP3 = N3.frac (198863687070423668353443462093606975574484861602605871496107521) (1546334933665751782805578633651065209726420821819541219436444359433328129) := rfl
  have hBridge2 : q11EdgeS003G030082P06LogP2 = N3.frac (340698581079842448254988533995351281198081) (1337218505795731292330575458875615031803638932481) := rfl
  have hBridge3 : q11EdgeS003G030082P06LogY = N3.frac (-24159758079) (1075351869697) := rfl
  have hInt4 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-24159758079 : Int) * (-24159758079 : Int) * (1156381643660833666871809 : Int) = (583693910435805770241 : Int) * 1075351869697 * 1075351869697 := rfl
  have hBridge8 : (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogY) = N3.frac (583693910435805770241) (1156381643660833666871809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P06LogY ^ 2) = (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogY) := pow_two q11EdgeS003G030082P06LogY
  have hBridge10 : (q11EdgeS003G030082P06LogY ^ 2) = N3.frac (583693910435805770241) (1156381643660833666871809) := hBridge9.trans hBridge8
  have hInt11 : (1337218505795731292330575458875615031803638932481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1546334933665751782805578633651065209726420821819541219436444359433328129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (340698581079842448254988533995351281198081 : Int) * (583693910435805770241 : Int) * (1546334933665751782805578633651065209726420821819541219436444359433328129 : Int) = (198863687070423668353443462093606975574484861602605871496107521 : Int) * 1337218505795731292330575458875615031803638932481 * 1156381643660833666871809 := rfl
  have hBridge15 : (q11EdgeS003G030082P06LogP2 * (q11EdgeS003G030082P06LogY ^ 2)) = N3.frac (198863687070423668353443462093606975574484861602605871496107521) (1546334933665751782805578633651065209726420821819541219436444359433328129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1546334933665751782805578633651065209726420821819541219436444359433328129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1546334933665751782805578633651065209726420821819541219436444359433328129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (198863687070423668353443462093606975574484861602605871496107521 : Int) * 1546334933665751782805578633651065209726420821819541219436444359433328129 = (198863687070423668353443462093606975574484861602605871496107521 : Int) * 1546334933665751782805578633651065209726420821819541219436444359433328129 := rfl
  have hBridge19 : (q11EdgeS003G030082P06LogP2 * (q11EdgeS003G030082P06LogY ^ 2)) = q11EdgeS003G030082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P06LogY ^ 2) 2 q11EdgeS003G030082P06LogP2 q11EdgeS003G030082P06LogP3 q11EdgeS003G030082P06LogP2_exact hBridge19
theorem q11EdgeS003G030082P06LogP4_exact : (q11EdgeS003G030082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G030082P06LogP4 := by
  have hBridge1 : q11EdgeS003G030082P06LogP4 = N3.frac (116075523149817978654455855950323405798695639536802735900038486193007315222758082561) (1788153332242568243857208451408765565666431180818362363006260487167562921796150977621201276815361) := rfl
  have hBridge2 : q11EdgeS003G030082P06LogP3 = N3.frac (198863687070423668353443462093606975574484861602605871496107521) (1546334933665751782805578633651065209726420821819541219436444359433328129) := rfl
  have hBridge3 : q11EdgeS003G030082P06LogY = N3.frac (-24159758079) (1075351869697) := rfl
  have hInt4 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-24159758079 : Int) * (-24159758079 : Int) * (1156381643660833666871809 : Int) = (583693910435805770241 : Int) * 1075351869697 * 1075351869697 := rfl
  have hBridge8 : (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogY) = N3.frac (583693910435805770241) (1156381643660833666871809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P06LogY ^ 2) = (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogY) := pow_two q11EdgeS003G030082P06LogY
  have hBridge10 : (q11EdgeS003G030082P06LogY ^ 2) = N3.frac (583693910435805770241) (1156381643660833666871809) := hBridge9.trans hBridge8
  have hInt11 : (1546334933665751782805578633651065209726420821819541219436444359433328129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1788153332242568243857208451408765565666431180818362363006260487167562921796150977621201276815361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (198863687070423668353443462093606975574484861602605871496107521 : Int) * (583693910435805770241 : Int) * (1788153332242568243857208451408765565666431180818362363006260487167562921796150977621201276815361 : Int) = (116075523149817978654455855950323405798695639536802735900038486193007315222758082561 : Int) * 1546334933665751782805578633651065209726420821819541219436444359433328129 * 1156381643660833666871809 := rfl
  have hBridge15 : (q11EdgeS003G030082P06LogP3 * (q11EdgeS003G030082P06LogY ^ 2)) = N3.frac (116075523149817978654455855950323405798695639536802735900038486193007315222758082561) (1788153332242568243857208451408765565666431180818362363006260487167562921796150977621201276815361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1788153332242568243857208451408765565666431180818362363006260487167562921796150977621201276815361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1788153332242568243857208451408765565666431180818362363006260487167562921796150977621201276815361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116075523149817978654455855950323405798695639536802735900038486193007315222758082561 : Int) * 1788153332242568243857208451408765565666431180818362363006260487167562921796150977621201276815361 = (116075523149817978654455855950323405798695639536802735900038486193007315222758082561 : Int) * 1788153332242568243857208451408765565666431180818362363006260487167562921796150977621201276815361 := rfl
  have hBridge19 : (q11EdgeS003G030082P06LogP3 * (q11EdgeS003G030082P06LogY ^ 2)) = q11EdgeS003G030082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P06LogY ^ 2) 3 q11EdgeS003G030082P06LogP3 q11EdgeS003G030082P06LogP4 q11EdgeS003G030082P06LogP3_exact hBridge19
theorem q11EdgeS003G030082P06LogP5_exact : (q11EdgeS003G030082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G030082P06LogP5 := by
  have hBridge1 : q11EdgeS003G030082P06LogP5 = N3.frac (67752576013199154521549328108495865584320965638337936797655241941869829337861382992934474172904874867201) (2067787689456257863846123908705956209006718534929303903297534903216732399828525089530948582636527947548860678682549058049) := rfl
  have hBridge2 : q11EdgeS003G030082P06LogP4 = N3.frac (116075523149817978654455855950323405798695639536802735900038486193007315222758082561) (1788153332242568243857208451408765565666431180818362363006260487167562921796150977621201276815361) := rfl
  have hBridge3 : q11EdgeS003G030082P06LogY = N3.frac (-24159758079) (1075351869697) := rfl
  have hInt4 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-24159758079 : Int) * (-24159758079 : Int) * (1156381643660833666871809 : Int) = (583693910435805770241 : Int) * 1075351869697 * 1075351869697 := rfl
  have hBridge8 : (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogY) = N3.frac (583693910435805770241) (1156381643660833666871809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P06LogY ^ 2) = (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogY) := pow_two q11EdgeS003G030082P06LogY
  have hBridge10 : (q11EdgeS003G030082P06LogY ^ 2) = N3.frac (583693910435805770241) (1156381643660833666871809) := hBridge9.trans hBridge8
  have hInt11 : (1788153332242568243857208451408765565666431180818362363006260487167562921796150977621201276815361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2067787689456257863846123908705956209006718534929303903297534903216732399828525089530948582636527947548860678682549058049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116075523149817978654455855950323405798695639536802735900038486193007315222758082561 : Int) * (583693910435805770241 : Int) * (2067787689456257863846123908705956209006718534929303903297534903216732399828525089530948582636527947548860678682549058049 : Int) = (67752576013199154521549328108495865584320965638337936797655241941869829337861382992934474172904874867201 : Int) * 1788153332242568243857208451408765565666431180818362363006260487167562921796150977621201276815361 * 1156381643660833666871809 := rfl
  have hBridge15 : (q11EdgeS003G030082P06LogP4 * (q11EdgeS003G030082P06LogY ^ 2)) = N3.frac (67752576013199154521549328108495865584320965638337936797655241941869829337861382992934474172904874867201) (2067787689456257863846123908705956209006718534929303903297534903216732399828525089530948582636527947548860678682549058049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2067787689456257863846123908705956209006718534929303903297534903216732399828525089530948582636527947548860678682549058049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2067787689456257863846123908705956209006718534929303903297534903216732399828525089530948582636527947548860678682549058049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67752576013199154521549328108495865584320965638337936797655241941869829337861382992934474172904874867201 : Int) * 2067787689456257863846123908705956209006718534929303903297534903216732399828525089530948582636527947548860678682549058049 = (67752576013199154521549328108495865584320965638337936797655241941869829337861382992934474172904874867201 : Int) * 2067787689456257863846123908705956209006718534929303903297534903216732399828525089530948582636527947548860678682549058049 := rfl
  have hBridge19 : (q11EdgeS003G030082P06LogP4 * (q11EdgeS003G030082P06LogY ^ 2)) = q11EdgeS003G030082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P06LogY ^ 2) 4 q11EdgeS003G030082P06LogP4 q11EdgeS003G030082P06LogP5 q11EdgeS003G030082P06LogP4_exact hBridge19
theorem q11EdgeS003G030082P06LogP6_exact : (q11EdgeS003G030082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G030082P06LogP6 := by
  have hBridge1 : q11EdgeS003G030082P06LogP6 = N3.frac (39546766035243389686621465100314638770745811445356118193737025786198913074496811199499324642702168847062412849834254392765441) (2391151727075064966361815413294909279359472373818504341226935757694011983090631832056658684387571061902056796362959265016466618183921889382640641) := rfl
  have hBridge2 : q11EdgeS003G030082P06LogP5 = N3.frac (67752576013199154521549328108495865584320965638337936797655241941869829337861382992934474172904874867201) (2067787689456257863846123908705956209006718534929303903297534903216732399828525089530948582636527947548860678682549058049) := rfl
  have hBridge3 : q11EdgeS003G030082P06LogY = N3.frac (-24159758079) (1075351869697) := rfl
  have hInt4 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-24159758079 : Int) * (-24159758079 : Int) * (1156381643660833666871809 : Int) = (583693910435805770241 : Int) * 1075351869697 * 1075351869697 := rfl
  have hBridge8 : (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogY) = N3.frac (583693910435805770241) (1156381643660833666871809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P06LogY ^ 2) = (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogY) := pow_two q11EdgeS003G030082P06LogY
  have hBridge10 : (q11EdgeS003G030082P06LogY ^ 2) = N3.frac (583693910435805770241) (1156381643660833666871809) := hBridge9.trans hBridge8
  have hInt11 : (2067787689456257863846123908705956209006718534929303903297534903216732399828525089530948582636527947548860678682549058049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2391151727075064966361815413294909279359472373818504341226935757694011983090631832056658684387571061902056796362959265016466618183921889382640641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (67752576013199154521549328108495865584320965638337936797655241941869829337861382992934474172904874867201 : Int) * (583693910435805770241 : Int) * (2391151727075064966361815413294909279359472373818504341226935757694011983090631832056658684387571061902056796362959265016466618183921889382640641 : Int) = (39546766035243389686621465100314638770745811445356118193737025786198913074496811199499324642702168847062412849834254392765441 : Int) * 2067787689456257863846123908705956209006718534929303903297534903216732399828525089530948582636527947548860678682549058049 * 1156381643660833666871809 := rfl
  have hBridge15 : (q11EdgeS003G030082P06LogP5 * (q11EdgeS003G030082P06LogY ^ 2)) = N3.frac (39546766035243389686621465100314638770745811445356118193737025786198913074496811199499324642702168847062412849834254392765441) (2391151727075064966361815413294909279359472373818504341226935757694011983090631832056658684387571061902056796362959265016466618183921889382640641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2391151727075064966361815413294909279359472373818504341226935757694011983090631832056658684387571061902056796362959265016466618183921889382640641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2391151727075064966361815413294909279359472373818504341226935757694011983090631832056658684387571061902056796362959265016466618183921889382640641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39546766035243389686621465100314638770745811445356118193737025786198913074496811199499324642702168847062412849834254392765441 : Int) * 2391151727075064966361815413294909279359472373818504341226935757694011983090631832056658684387571061902056796362959265016466618183921889382640641 = (39546766035243389686621465100314638770745811445356118193737025786198913074496811199499324642702168847062412849834254392765441 : Int) * 2391151727075064966361815413294909279359472373818504341226935757694011983090631832056658684387571061902056796362959265016466618183921889382640641 := rfl
  have hBridge19 : (q11EdgeS003G030082P06LogP5 * (q11EdgeS003G030082P06LogY ^ 2)) = q11EdgeS003G030082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P06LogY ^ 2) 5 q11EdgeS003G030082P06LogP5 q11EdgeS003G030082P06LogP6 q11EdgeS003G030082P06LogP5_exact hBridge19
def q11EdgeS003G030082P06LogPositive : QI := ⟨((356354983365 : Rat) / 549755813888), ((178177491683 : Rat) / 274877906944)⟩
theorem q11EdgeS003G030082P06LogPositive_exact : logPos q11EdgeS003G030082P06LogArgument q11EdgeS003G030082P06LogK = q11EdgeS003G030082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G030082P06LogArgument q11EdgeS003G030082P06LogK q11EdgeS003G030082P06LogDown q11EdgeS003G030082P06LogUp q11EdgeS003G030082P06LogY q11EdgeS003G030082P06LogH0 q11EdgeS003G030082P06LogP6 q11EdgeS003G030082P06LogPositive
    q11EdgeS003G030082P06LogDown_exact q11EdgeS003G030082P06LogUp_exact q11EdgeS003G030082P06LogY_exact q11EdgeS003G030082P06LogH0_exact q11EdgeS003G030082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P06LogDown = N3.frac (525596055809) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G030082P06LogUp = N3.frac (1051192111619) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G030082P06LogY = N3.frac (-24159758079) (1075351869697) := rfl
  have hBridge7 : q11EdgeS003G030082P06LogH0 = N3.frac (113747463844560553583318700803441976378637108732935592544276182977490585598077689384815413162397830280526789483547600049044) (113728322920094182511536814978827591495369519421111714681364419676920281990568879924202172045009037115187337327540198192695) := rfl
  have hBridge8 : q11EdgeS003G030082P06LogP6 = N3.frac (39546766035243389686621465100314638770745811445356118193737025786198913074496811199499324642702168847062412849834254392765441) (2391151727075064966361815413294909279359472373818504341226935757694011983090631832056658684387571061902056796362959265016466618183921889382640641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (525596055809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 525596055808 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G030082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1075351869697 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1075351869696 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-24159758079 : Int) * 1 < (0 : Int) * 1075351869697 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24159758078 rfl
  have hBridge16 : q11EdgeS003G030082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G030082P06LogY) = N3.frac (24159758079) (1075351869697) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-24159758079) (1075351869697))
  have hInt18 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (113728322920094182511536814978827591495369519421111714681364419676920281990568879924202172045009037115187337327540198192695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (122297964689627457895113873260330605983556948827396835476914833302587601917378721947153893349628934099078370349589391416440508537263415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-24159758079 : Int) * (113747463844560553583318700803441976378637108732935592544276182977490585598077689384815413162397830280526789483547600049044 : Int) * (122297964689627457895113873260330605983556948827396835476914833302587601917378721947153893349628934099078370349589391416440508537263415 : Int) = (-2748111208584382234639296381367741079821505050719742135358228676897710450549598502984446718073963919132027938601071367865951575226476 : Int) * 1075351869697 * 113728322920094182511536814978827591495369519421111714681364419676920281990568879924202172045009037115187337327540198192695 := rfl
  have hBridge22 : (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogH0) = N3.frac (-2748111208584382234639296381367741079821505050719742135358228676897710450549598502984446718073963919132027938601071367865951575226476) (122297964689627457895113873260330605983556948827396835476914833302587601917378721947153893349628934099078370349589391416440508537263415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (122297964689627457895113873260330605983556948827396835476914833302587601917378721947153893349628934099078370349589391416440508537263415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (122297964689627457895113873260330605983556948827396835476914833302587601917378721947153893349628934099078370349589391416440508537263415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2748111208584382234639296381367741079821505050719742135358228676897710450549598502984446718073963919132027938601071367865951575226476 : Int) * (122297964689627457895113873260330605983556948827396835476914833302587601917378721947153893349628934099078370349589391416440508537263415 : Int) = (-5496222417168764469278592762735482159643010101439484270716457353795420901099197005968893436147927838264055877202142735731903150452952 : Int) * 1 * 122297964689627457895113873260330605983556948827396835476914833302587601917378721947153893349628934099078370349589391416440508537263415 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogH0)) = N3.frac (-5496222417168764469278592762735482159643010101439484270716457353795420901099197005968893436147927838264055877202142735731903150452952) (122297964689627457895113873260330605983556948827396835476914833302587601917378721947153893349628934099078370349589391416440508537263415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2391151727075064966361815413294909279359472373818504341226935757694011983090631832056658684387571061902056796362959265016466618183921889382640641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2571329480439381768644920616473873484811203507753147554674496646014361139237633689207192417094746764804828501058794235071306301356667022371827426354408555777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24159758079 : Int) * (39546766035243389686621465100314638770745811445356118193737025786198913074496811199499324642702168847062412849834254392765441 : Int) * (2571329480439381768644920616473873484811203507753147554674496646014361139237633689207192417094746764804828501058794235071306301356667022371827426354408555777 : Int) = (955440300218294282712698219672143139483492746922353143563216995939550516852593063236841489291567512193638244266016541376556102351747839 : Int) * 1075351869697 * 2391151727075064966361815413294909279359472373818504341226935757694011983090631832056658684387571061902056796362959265016466618183921889382640641 := rfl
  have hBridge32 : ((-q11EdgeS003G030082P06LogY) * q11EdgeS003G030082P06LogP6) = N3.frac (955440300218294282712698219672143139483492746922353143563216995939550516852593063236841489291567512193638244266016541376556102351747839) (2571329480439381768644920616473873484811203507753147554674496646014361139237633689207192417094746764804828501058794235071306301356667022371827426354408555777) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1075351869697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-24159758079 : Int) * (-24159758079 : Int) * (1156381643660833666871809 : Int) = (583693910435805770241 : Int) * 1075351869697 * 1075351869697 := rfl
  have hBridge37 : (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogY) = N3.frac (583693910435805770241) (1156381643660833666871809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G030082P06LogY ^ 2) = (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogY) := pow_two q11EdgeS003G030082P06LogY
  have hBridge39 : (q11EdgeS003G030082P06LogY ^ 2) = N3.frac (583693910435805770241) (1156381643660833666871809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1156381643660833666871809 - (583693910435805770241 : Int) * 1) * (1156381643660833666871809 : Int) = (1155797949750397861101568 : Int) * 1 * 1156381643660833666871809 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G030082P06LogY ^ 2)) = N3.frac (1155797949750397861101568) (1156381643660833666871809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2571329480439381768644920616473873484811203507753147554674496646014361139237633689207192417094746764804828501058794235071306301356667022371827426354408555777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1156381643660833666871809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2570031579034872155080509178267148217221642871665516582065664670860990804801588769373808464517604010561511766758387533664600692995306514131555817830328827904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1155797949750397861101568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (955440300218294282712698219672143139483492746922353143563216995939550516852593063236841489291567512193638244266016541376556102351747839 : Int) * 1156381643660833666871809 * (2570031579034872155080509178267148217221642871665516582065664670860990804801588769373808464517604010561511766758387533664600692995306514131555817830328827904 : Int) = (955440300218294282712698219672143139483492746922353143563216995939550516852593063236841489291567512193638244266016541376556102351747839 : Int) * 2571329480439381768644920616473873484811203507753147554674496646014361139237633689207192417094746764804828501058794235071306301356667022371827426354408555777 * (1155797949750397861101568 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G030082P06LogY) * q11EdgeS003G030082P06LogP6) / ((1 : Rat) - (q11EdgeS003G030082P06LogY ^ 2))) = N3.frac (955440300218294282712698219672143139483492746922353143563216995939550516852593063236841489291567512193638244266016541376556102351747839) (2570031579034872155080509178267148217221642871665516582065664670860990804801588769373808464517604010561511766758387533664600692995306514131555817830328827904) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2570031579034872155080509178267148217221642871665516582065664670860990804801588769373808464517604010561511766758387533664600692995306514131555817830328827904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1285015789517436077540254589133574108610821435832758291032832335430495402400794384686904232258802005280755883379193766832300346497653257065777908915164413952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (955440300218294282712698219672143139483492746922353143563216995939550516852593063236841489291567512193638244266016541376556102351747839 : Int) * (1285015789517436077540254589133574108610821435832758291032832335430495402400794384686904232258802005280755883379193766832300346497653257065777908915164413952 : Int) = (955440300218294282712698219672143139483492746922353143563216995939550516852593063236841489291567512193638244266016541376556102351747839 : Int) * 1 * 2570031579034872155080509178267148217221642871665516582065664670860990804801588769373808464517604010561511766758387533664600692995306514131555817830328827904 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G030082P06LogY) * q11EdgeS003G030082P06LogP6) / ((1 : Rat) - (q11EdgeS003G030082P06LogY ^ 2)))) = N3.frac (955440300218294282712698219672143139483492746922353143563216995939550516852593063236841489291567512193638244266016541376556102351747839) (1285015789517436077540254589133574108610821435832758291032832335430495402400794384686904232258802005280755883379193766832300346497653257065777908915164413952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G030082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G030082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G030082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G030082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1051192111619 : Int) * 549755813888 - (525596055809 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G030082P06LogUp - q11EdgeS003G030082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1051192111618 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (525596055809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1051192111618 : Int) = (1 : Int) * 1099511627776 * (525596055809 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G030082P06LogUp - q11EdgeS003G030082P06LogDown) / q11EdgeS003G030082P06LogDown) = N3.frac (1) (1051192111618) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (122297964689627457895113873260330605983556948827396835476914833302587601917378721947153893349628934099078370349589391416440508537263415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1285015789517436077540254589133574108610821435832758291032832335430495402400794384686904232258802005280755883379193766832300346497653257065777908915164413952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6425078947587180387701272945667870543054107179163791455164161677152477012003971923434521161294010026403779416895968834161501732488266285328889544575822069760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5496222417168764469278592762735482159643010101439484270716457353795420901099197005968893436147927838264055877202142735731903150452952 : Int) * 1285015789517436077540254589133574108610821435832758291032832335430495402400794384686904232258802005280755883379193766832300346497653257065777908915164413952 - (955440300218294282712698219672143139483492746922353143563216995939550516852593063236841489291567512193638244266016541376556102351747839 : Int) * 122297964689627457895113873260330605983556948827396835476914833302587601917378721947153893349628934099078370349589391416440508537263415) * (6425078947587180387701272945667870543054107179163791455164161677152477012003971923434521161294010026403779416895968834161501732488266285328889544575822069760 : Int) = (-288751027324356086661059105001199071481925131032693925853055892722543352866730492313134620015119445524829352956912685309966049221590808594942885108162258683 : Int) * 122297964689627457895113873260330605983556948827396835476914833302587601917378721947153893349628934099078370349589391416440508537263415 * 1285015789517436077540254589133574108610821435832758291032832335430495402400794384686904232258802005280755883379193766832300346497653257065777908915164413952 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082P06LogY) * q11EdgeS003G030082P06LogP6) / ((1 : Rat) - (q11EdgeS003G030082P06LogY ^ 2))))) = N3.frac (-288751027324356086661059105001199071481925131032693925853055892722543352866730492313134620015119445524829352956912685309966049221590808594942885108162258683) (6425078947587180387701272945667870543054107179163791455164161677152477012003971923434521161294010026403779416895968834161501732488266285328889544575822069760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G030082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6425078947587180387701272945667870543054107179163791455164161677152477012003971923434521161294010026403779416895968834161501732488266285328889544575822069760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (612743277319639242906691832129275373750124662319544930950561683383224202347180549949123493317986490860345784844967730919027493714167240651024774987776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-288751027324356086661059105001199071481925131032693925853055892722543352866730492313134620015119445524829352956912685309966049221590808594942885108162258683 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 6425078947587180387701272945667870543054107179163791455164161677152477012003971923434521161294010026403779416895968834161501732488266285328889544575822069760) * (612743277319639242906691832129275373750124662319544930950561683383224202347180549949123493317986490860345784844967730919027493714167240651024774987776000000000000000000000 : Int) = (397183831221652853256296288249279204651628937584722017670786807302906390272255534666941005657832368866795015292161662180804791237098331214654550715105759506171434370889717 : Int) * 6425078947587180387701272945667870543054107179163791455164161677152477012003971923434521161294010026403779416895968834161501732488266285328889544575822069760 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082P06LogY) * q11EdgeS003G030082P06LogP6) / ((1 : Rat) - (q11EdgeS003G030082P06LogY ^ 2))))) + ((q11EdgeS003G030082P06LogK : Rat) * L2.lo)) = N3.frac (397183831221652853256296288249279204651628937584722017670786807302906390272255534666941005657832368866795015292161662180804791237098331214654550715105759506171434370889717) (612743277319639242906691832129275373750124662319544930950561683383224202347180549949123493317986490860345784844967730919027493714167240651024774987776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (122297964689627457895113873260330605983556948827396835476914833302587601917378721947153893349628934099078370349589391416440508537263415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1285015789517436077540254589133574108610821435832758291032832335430495402400794384686904232258802005280755883379193766832300346497653257065777908915164413952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6425078947587180387701272945667870543054107179163791455164161677152477012003971923434521161294010026403779416895968834161501732488266285328889544575822069760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5496222417168764469278592762735482159643010101439484270716457353795420901099197005968893436147927838264055877202142735731903150452952 : Int) * 1285015789517436077540254589133574108610821435832758291032832335430495402400794384686904232258802005280755883379193766832300346497653257065777908915164413952 + (955440300218294282712698219672143139483492746922353143563216995939550516852593063236841489291567512193638244266016541376556102351747839 : Int) * 122297964689627457895113873260330605983556948827396835476914833302587601917378721947153893349628934099078370349589391416440508537263415) * (6425078947587180387701272945667870543054107179163791455164161677152477012003971923434521161294010026403779416895968834161501732488266285328889544575822069760 : Int) = (-288751027324356086651504701999016128654798148835972494458220965253319821431098322353739114846593514892460938063997010188029666778930643181177324084644780293 : Int) * 122297964689627457895113873260330605983556948827396835476914833302587601917378721947153893349628934099078370349589391416440508537263415 * 1285015789517436077540254589133574108610821435832758291032832335430495402400794384686904232258802005280755883379193766832300346497653257065777908915164413952 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082P06LogY) * q11EdgeS003G030082P06LogP6) / ((1 : Rat) - (q11EdgeS003G030082P06LogY ^ 2))))) = N3.frac (-288751027324356086651504701999016128654798148835972494458220965253319821431098322353739114846593514892460938063997010188029666778930643181177324084644780293) (6425078947587180387701272945667870543054107179163791455164161677152477012003971923434521161294010026403779416895968834161501732488266285328889544575822069760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6425078947587180387701272945667870543054107179163791455164161677152477012003971923434521161294010026403779416895968834161501732488266285328889544575822069760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1051192111618 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6425078947587180387701272945667870543054107179163791455164161677152477012003971923434521161294010026403779416895968834161501732488266285328889544575822069760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-288751027324356086651504701999016128654798148835972494458220965253319821431098322353739114846593514892460938063997010188029666778930643181177324084644780293 : Int) * 1051192111618 + (1 : Int) * 6425078947587180387701272945667870543054107179163791455164161677152477012003971923434521161294010026403779416895968834161501732488266285328889544575822069760) * (6425078947587180387701272945667870543054107179163791455164161677152477012003971923434521161294010026403779416895968834161501732488266285328889544575822069760 : Int) = (-288751027318243903277432699414776057860918773163568258717511554842413735356777968347511234063357984277587010317775851504190102873043747461646791258320115973 : Int) * 6425078947587180387701272945667870543054107179163791455164161677152477012003971923434521161294010026403779416895968834161501732488266285328889544575822069760 * 1051192111618 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082P06LogY) * q11EdgeS003G030082P06LogP6) / ((1 : Rat) - (q11EdgeS003G030082P06LogY ^ 2))))) + ((q11EdgeS003G030082P06LogUp - q11EdgeS003G030082P06LogDown) / q11EdgeS003G030082P06LogDown)) = N3.frac (-288751027318243903277432699414776057860918773163568258717511554842413735356777968347511234063357984277587010317775851504190102873043747461646791258320115973) (6425078947587180387701272945667870543054107179163791455164161677152477012003971923434521161294010026403779416895968834161501732488266285328889544575822069760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G030082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6425078947587180387701272945667870543054107179163791455164161677152477012003971923434521161294010026403779416895968834161501732488266285328889544575822069760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (612743277319639242906691832129275373750124662319544930950561683383224202347180549949123493317986490860345784844967730919027493714167240651024774987776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-288751027318243903277432699414776057860918773163568258717511554842413735356777968347511234063357984277587010317775851504190102873043747461646791258320115973 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 6425078947587180387701272945667870543054107179163791455164161677152477012003971923434521161294010026403779416895968834161501732488266285328889544575822069760) * (612743277319639242906691832129275373750124662319544930950561683383224202347180549949123493317986490860345784844967730919027493714167240651024774987776000000000000000000000 : Int) = (397183831222235756487921986771275721261651256502453640145323554764157974226600921710205000157398011526046882948910514322392976143623278377993936280132081775165659829471243 : Int) * 6425078947587180387701272945667870543054107179163791455164161677152477012003971923434521161294010026403779416895968834161501732488266285328889544575822069760 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082P06LogY) * q11EdgeS003G030082P06LogP6) / ((1 : Rat) - (q11EdgeS003G030082P06LogY ^ 2))))) + ((q11EdgeS003G030082P06LogUp - q11EdgeS003G030082P06LogDown) / q11EdgeS003G030082P06LogDown)) + ((q11EdgeS003G030082P06LogK : Rat) * L2.hi)) = N3.frac (397183831222235756487921986771275721261651256502453640145323554764157974226600921710205000157398011526046882948910514322392976143623278377993936280132081775165659829471243) (612743277319639242906691832129275373750124662319544930950561683383224202347180549949123493317986490860345784844967730919027493714167240651024774987776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (612743277319639242906691832129275373750124662319544930950561683383224202347180549949123493317986490860345784844967730919027493714167240651024774987776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (712709966730 : Int) * 612743277319639242906691832129275373750124662319544930950561683383224202347180549949123493317986490860345784844967730919027493714167240651024774987776000000000000000000000 ≤ (397183831221652853256296288249279204651628937584722017670786807302906390272255534666941005657832368866795015292161662180804791237098331214654550715105759506171434370889717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 316330953394469842693282880759500758607859191158873941414134369010177069130595030082164364805358386854791686934816665822428698750245400348309349930859722849707248049979392 rfl
  have hInt115 : (397183831221652853256296288249279204651628937584722017670786807302906390272255534666941005657832368866795015292161662180804791237098331214654550715105759506171434370889717 : Int) * 1099511627776 < ((712709966730 : Int)+1) * 612743277319639242906691832129275373750124662319544930950561683383224202347180549949123493317986490860345784844967730919027493714167240651024774987776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296412323925169400213408951369774615142265471160670989536427314373047133216585519866959128512628104005554097910151065096598794963921840302715425056916277150292751950020607 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082P06LogY) * q11EdgeS003G030082P06LogP6) / ((1 : Rat) - (q11EdgeS003G030082P06LogY ^ 2))))) + ((q11EdgeS003G030082P06LogK : Rat) * L2.lo))) = N3.frac (712709966730) 1099511627776 := root129_rdn_cert (712709966730 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (612743277319639242906691832129275373750124662319544930950561683383224202347180549949123493317986490860345784844967730919027493714167240651024774987776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((712709966732 : Int)-1) * 612743277319639242906691832129275373750124662319544930950561683383224202347180549949123493317986490860345784844967730919027493714167240651024774987776000000000000000000000 < (397183831222235756487921986771275721261651256502453640145323554764157974226600921710205000157398011526046882948910514322392976143623278377993936280132081775165659829471243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 344496557115493144460018367917686653783029385326733323112937245527572243239348808442371156724938209634503152307017747325920264151759734231053669211682291159020968312045567 rfl
  have hInt119 : (397183831222235756487921986771275721261651256502453640145323554764157974226600921710205000157398011526046882948910514322392976143623278377993936280132081775165659829471243 : Int) * 1099511627776 ≤ (712709966732 : Int) * 612743277319639242906691832129275373750124662319544930950561683383224202347180549949123493317986490860345784844967730919027493714167240651024774987776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 268246720204146098446673464211588719967095276992811607837624437855651959107831741506752336593048281225842632537949983593107229562407506419971105776093708840979031687954432 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082P06LogY) * q11EdgeS003G030082P06LogP6) / ((1 : Rat) - (q11EdgeS003G030082P06LogY ^ 2))))) + ((q11EdgeS003G030082P06LogUp - q11EdgeS003G030082P06LogDown) / q11EdgeS003G030082P06LogDown)) + ((q11EdgeS003G030082P06LogK : Rat) * L2.hi))) = N3.frac (712709966732) 1099511627776 := root129_rup_cert (712709966732 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G030082P06LogPositive.lo = N3.frac (356354983365) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G030082P06LogPositive.hi = N3.frac (178177491683) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (712709966730 : Int) * 549755813888 = (356354983365 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082P06LogY) * q11EdgeS003G030082P06LogP6) / ((1 : Rat) - (q11EdgeS003G030082P06LogY ^ 2))))) + ((q11EdgeS003G030082P06LogK : Rat) * L2.lo))) = q11EdgeS003G030082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (712709966732 : Int) * 274877906944 = (178177491683 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G030082P06LogY * q11EdgeS003G030082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082P06LogY) * q11EdgeS003G030082P06LogP6) / ((1 : Rat) - (q11EdgeS003G030082P06LogY ^ 2))))) + ((q11EdgeS003G030082P06LogUp - q11EdgeS003G030082P06LogDown) / q11EdgeS003G030082P06LogDown)) + ((q11EdgeS003G030082P06LogK : Rat) * L2.hi))) = q11EdgeS003G030082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G030082P06LogValue : QI := ⟨((356354983365 : Rat) / 549755813888), ((178177491683 : Rat) / 274877906944)⟩
theorem q11EdgeS003G030082P06LogValue_exact : logI q11EdgeS003G030082P06LogArgument = q11EdgeS003G030082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G030082P06LogArgument q11EdgeS003G030082P06LogK q11EdgeS003G030082P06LogPositive q11EdgeS003G030082P06LogValue q11EdgeS003G030082P06LogK_exact q11EdgeS003G030082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P06LogArgument = N3.frac (191078870901956036493312194670815361) (99931039272867182911115034025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99931039272867182911115034025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99931039272867182911115034024999999 rfl
  have hInt7 : (0 : Int) * 99931039272867182911115034025000000 < (191078870901956036493312194670815361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191078870901956036493312194670815360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G030082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082P06LogPositive.lo = N3.frac (356354983365) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G030082P06LogPositive.hi = N3.frac (178177491683) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G030082P06LogValue.lo = N3.frac (356354983365) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G030082P06LogValue.hi = N3.frac (178177491683) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (356354983365 : Int) * 549755813888 = (356354983365 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G030082P06LogPositive.lo = q11EdgeS003G030082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (178177491683 : Int) * 274877906944 = (178177491683 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G030082P06LogPositive.hi = q11EdgeS003G030082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G030082P06AtanMagnitude : Rat := ((138870887087810827 : Rat) / 44111930078125000)
def q11EdgeS003G030082P06AtanReduced : Rat := ((44111930078125000 : Rat) / 138870887087810827)
def q11EdgeS003G030082P06AtanRatio : Rat := ((37576833224689173 : Rat) / 599595478429368308)
def q11EdgeS003G030082P06AtanDown : Rat := ((4306670763 : Rat) / 68719476736)
def q11EdgeS003G030082P06AtanUp : Rat := ((68906732209 : Rat) / 1099511627776)
def q11EdgeS003G030082P06AtanIndex : Nat := 1
theorem q11EdgeS003G030082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G030082P06AtanArgument = q11EdgeS003G030082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G030082P06AtanArgument = N3.frac (138870887087810827) (44111930078125000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (44111930078125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44111930078124999 rfl
  have hInt5 : (0 : Int) * 44111930078125000 ≤ (138870887087810827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138870887087810827 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G030082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G030082P06AtanMagnitude = N3.frac (138870887087810827) (44111930078125000) := rfl
  have hInt8 : (44111930078125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44111930078125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (138870887087810827 : Int) * 44111930078125000 = (138870887087810827 : Int) * 44111930078125000 := rfl
  have hBridge11 : q11EdgeS003G030082P06AtanArgument = q11EdgeS003G030082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G030082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G030082P06AtanMagnitude = q11EdgeS003G030082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G030082P06AtanMagnitude = N3.frac (138870887087810827) (44111930078125000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (44111930078125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44111930078124999 rfl
  have hInt5 : (1 : Int) * 44111930078125000 < (138870887087810827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94758957009685826 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G030082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (44111930078125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (138870887087810827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (138870887087810827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 44111930078125000 * (138870887087810827 : Int) = (44111930078125000 : Int) * 1 * (138870887087810827 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G030082P06AtanMagnitude) = N3.frac (44111930078125000) (138870887087810827) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G030082P06AtanReduced = N3.frac (44111930078125000) (138870887087810827) := rfl
  have hInt14 : (138870887087810827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (138870887087810827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (44111930078125000 : Int) * 138870887087810827 = (44111930078125000 : Int) * 138870887087810827 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G030082P06AtanMagnitude) = q11EdgeS003G030082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G030082P06AtanIndex_exact : atIdx q11EdgeS003G030082P06AtanReduced = q11EdgeS003G030082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G030082P06AtanReduced = N3.frac (44111930078125000) (138870887087810827) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (138870887087810827 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138870887087810826 rfl
  have hInt12 : (1 : Int) * 138870887087810827 ≤ (44111930078125000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214024553537189173 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G030082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (138870887087810827 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138870887087810826 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (44111930078125000 : Int) * 8 < (3 : Int) * 138870887087810827 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63717220638432480 rfl
  have hBridge25 : q11EdgeS003G030082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G030082P06AtanIndex]
theorem q11EdgeS003G030082P06AtanRatio_exact : (q11EdgeS003G030082P06AtanReduced - (q11EdgeS003G030082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G030082P06AtanReduced * ((q11EdgeS003G030082P06AtanIndex : Rat) / 4)) = q11EdgeS003G030082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G030082P06AtanReduced = N3.frac (44111930078125000) (138870887087810827) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G030082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G030082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G030082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G030082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (138870887087810827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (555483548351243308 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((44111930078125000 : Int) * 4 - (1 : Int) * 138870887087810827) * (555483548351243308 : Int) = (37576833224689173 : Int) * 138870887087810827 * 4 := rfl
  have hBridge16 : (q11EdgeS003G030082P06AtanReduced - ((q11EdgeS003G030082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (37576833224689173) (555483548351243308) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (138870887087810827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (138870887087810827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44111930078125000 : Int) * (1 : Int) * (138870887087810827 : Int) = (11027982519531250 : Int) * 138870887087810827 * 4 := rfl
  have hBridge22 : (q11EdgeS003G030082P06AtanReduced * ((q11EdgeS003G030082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (11027982519531250) (138870887087810827) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (138870887087810827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (138870887087810827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 138870887087810827 + (11027982519531250 : Int) * 1) * (138870887087810827 : Int) = (149898869607342077 : Int) * 1 * 138870887087810827 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G030082P06AtanReduced * ((q11EdgeS003G030082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (149898869607342077) (138870887087810827) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (555483548351243308 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (138870887087810827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (599595478429368308 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (149898869607342077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (37576833224689173 : Int) * 138870887087810827 * (599595478429368308 : Int) = (37576833224689173 : Int) * 555483548351243308 * (149898869607342077 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G030082P06AtanReduced - ((q11EdgeS003G030082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082P06AtanReduced * ((q11EdgeS003G030082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (37576833224689173) (599595478429368308) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G030082P06AtanRatio = N3.frac (37576833224689173) (599595478429368308) := rfl
  have hInt35 : (599595478429368308 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (599595478429368308 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (37576833224689173 : Int) * 599595478429368308 = (37576833224689173 : Int) * 599595478429368308 := rfl
  have hBridge38 : ((q11EdgeS003G030082P06AtanReduced - ((q11EdgeS003G030082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082P06AtanReduced * ((q11EdgeS003G030082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G030082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G030082P06AtanDown_exact : rdn q11EdgeS003G030082P06AtanRatio = q11EdgeS003G030082P06AtanDown := by
  have hBridge1 : q11EdgeS003G030082P06AtanRatio = N3.frac (37576833224689173) (599595478429368308) := rfl
  have hInt2 : 0 < (599595478429368308 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (68906732208 : Int) * 599595478429368308 ≤ (37576833224689173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 285149314915205184 rfl
  have hInt4 : (37576833224689173 : Int) * 1099511627776 < ((68906732208 : Int)+1) * 599595478429368308 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314446163514163123 rfl
  have hBridge5 : (rdn q11EdgeS003G030082P06AtanRatio) = N3.frac (68906732208) 1099511627776 := root129_rdn_cert (68906732208 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082P06AtanDown = N3.frac (4306670763) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68906732208 : Int) * 68719476736 = (4306670763 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G030082P06AtanRatio) = q11EdgeS003G030082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G030082P06AtanUp_exact : rup q11EdgeS003G030082P06AtanRatio = q11EdgeS003G030082P06AtanUp := by
  have hBridge1 : q11EdgeS003G030082P06AtanRatio = N3.frac (37576833224689173) (599595478429368308) := rfl
  have hInt2 : 0 < (599595478429368308 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((68906732209 : Int)-1) * 599595478429368308 < (37576833224689173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285149314915205183 rfl
  have hInt4 : (37576833224689173 : Int) * 1099511627776 ≤ (68906732209 : Int) * 599595478429368308 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 314446163514163124 rfl
  have hBridge5 : (rup q11EdgeS003G030082P06AtanRatio) = N3.frac (68906732209) 1099511627776 := root129_rup_cert (68906732209 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082P06AtanUp = N3.frac (68906732209) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68906732209 : Int) * 1099511627776 = (68906732209 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G030082P06AtanRatio) = q11EdgeS003G030082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G030082P06AtanH0 : Rat := ((903007921829562327593284698985471688213172648087598700388596262814669165662170076545083534608606622628221997077 : Rat) / (385 * 2 ^ 360))
def q11EdgeS003G030082P06AtanH1 : Rat := ((191019502475160213825475973881939566341646326475468217405919194388371512094658195842904521 : Rat) / (1155 * 2 ^ 288))
def q11EdgeS003G030082P06AtanH2 : Rat := ((8086366566427595070995754248146707422056622943909089796517116903077 : Rat) / (385 * 2 ^ 216))
def q11EdgeS003G030082P06AtanH3 : Rat := ((244561243952081966782895302506150276930159831 : Rat) / (77 * 2 ^ 144))
def q11EdgeS003G030082P06AtanH4 : Rat := ((51779104594018186331135 : Rat) / (99 * 2 ^ 72))
def q11EdgeS003G030082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082P06AtanP1 : Rat := ((18547413060879002169 : Rat) / (1 * 2 ^ 72))
def q11EdgeS003G030082P06AtanP2 : Rat := ((344006531250864996218930499093106704561 : Rat) / (1 * 2 ^ 144))
def q11EdgeS003G030082P06AtanP3 : Rat := ((6380431230749974054287518772914422155711346292917561192809 : Rat) / (1 * 2 ^ 216))
def q11EdgeS003G030082P06AtanP4 : Rat := ((118340493543252355260138041374160580504213973349693689100239470312209338202721 : Rat) / (1 * 2 ^ 288))
def q11EdgeS003G030082P06AtanP5 : Rat := ((2194910015574985959332693321573946194988338525158103872431850149000875909658947518398506320701849 : Rat) / (1 * 2 ^ 360))
def q11EdgeS003G030082P06AtanP6 : Rat := ((40709902690329628655894061437933372634939329708502600821699305785336687383902486456089109336007476971005074873310481 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS003G030082P06AtanH6_exact : hsum (-q11EdgeS003G030082P06AtanDown ^ 2) 6 0 = q11EdgeS003G030082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G030082P06AtanDown = N3.frac (4306670763) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4306670763 : Int) * (4306670763 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (18547413060879002169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanDown) = N3.frac (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P06AtanDown ^ 2) = (q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanDown) := pow_two q11EdgeS003G030082P06AtanDown
  have hBridge8 : (q11EdgeS003G030082P06AtanDown ^ 2) = N3.frac (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P06AtanDown ^ 2)) = N3.frac (-18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G030082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G030082P06AtanH5_exact : hsum (-q11EdgeS003G030082P06AtanDown ^ 2) 5 1 = q11EdgeS003G030082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G030082P06AtanDown = N3.frac (4306670763) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4306670763 : Int) * (4306670763 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (18547413060879002169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanDown) = N3.frac (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P06AtanDown ^ 2) = (q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanDown) := pow_two q11EdgeS003G030082P06AtanDown
  have hBridge8 : (q11EdgeS003G030082P06AtanDown ^ 2) = N3.frac (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P06AtanDown ^ 2)) = N3.frac (-18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-18547413060879002169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P06AtanDown ^ 2)) * q11EdgeS003G030082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082P06AtanDown ^ 2)) * q11EdgeS003G030082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082P06AtanDown ^ 2)) * q11EdgeS003G030082P06AtanH6)) = q11EdgeS003G030082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P06AtanDown ^ 2) 5 0 q11EdgeS003G030082P06AtanH6 q11EdgeS003G030082P06AtanH5 q11EdgeS003G030082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_732e86526a26302b : q11EdgeS003G030082P06AtanH4 = N3.frac (51779104594018186331135) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G030082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P06AtanH4_exact : hsum (-q11EdgeS003G030082P06AtanDown ^ 2) 4 2 = q11EdgeS003G030082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G030082P06AtanDown = N3.frac (4306670763) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4306670763 : Int) * (4306670763 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (18547413060879002169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanDown) = N3.frac (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P06AtanDown ^ 2) = (q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanDown) := pow_two q11EdgeS003G030082P06AtanDown
  have hBridge8 : (q11EdgeS003G030082P06AtanDown ^ 2) = N3.frac (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P06AtanDown ^ 2)) = N3.frac (-18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P06AtanH4 = N3.frac (51779104594018186331135) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_732e86526a26302b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18547413060879002169 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-18547413060879002169 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P06AtanDown ^ 2)) * q11EdgeS003G030082P06AtanH5) = N3.frac (-18547413060879002169) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-18547413060879002169 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51779104594018186331135 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082P06AtanDown ^ 2)) * q11EdgeS003G030082P06AtanH5)) = N3.frac (51779104594018186331135) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51779104594018186331135 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51779104594018186331135 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082P06AtanDown ^ 2)) * q11EdgeS003G030082P06AtanH5)) = q11EdgeS003G030082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P06AtanDown ^ 2) 4 1 q11EdgeS003G030082P06AtanH5 q11EdgeS003G030082P06AtanH4 q11EdgeS003G030082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_95a32c821e694922 : q11EdgeS003G030082P06AtanH3 = N3.frac (244561243952081966782895302506150276930159831) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G030082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P06AtanH3_exact : hsum (-q11EdgeS003G030082P06AtanDown ^ 2) 3 3 = q11EdgeS003G030082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G030082P06AtanDown = N3.frac (4306670763) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4306670763 : Int) * (4306670763 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (18547413060879002169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanDown) = N3.frac (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P06AtanDown ^ 2) = (q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanDown) := pow_two q11EdgeS003G030082P06AtanDown
  have hBridge8 : (q11EdgeS003G030082P06AtanDown ^ 2) = N3.frac (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P06AtanDown ^ 2)) = N3.frac (-18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P06AtanH3 = N3.frac (244561243952081966782895302506150276930159831) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_95a32c821e694922
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P06AtanH4 = N3.frac (51779104594018186331135) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_732e86526a26302b
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18547413060879002169 : Int) * (51779104594018186331135 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-106707604536412539142514070425957090803535 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P06AtanDown ^ 2)) * q11EdgeS003G030082P06AtanH4) = N3.frac (-106707604536412539142514070425957090803535) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-106707604536412539142514070425957090803535 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (244561243952081966782895302506150276930159831 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082P06AtanDown ^ 2)) * q11EdgeS003G030082P06AtanH4)) = N3.frac (244561243952081966782895302506150276930159831) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (244561243952081966782895302506150276930159831 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (244561243952081966782895302506150276930159831 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082P06AtanDown ^ 2)) * q11EdgeS003G030082P06AtanH4)) = q11EdgeS003G030082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P06AtanDown ^ 2) 3 2 q11EdgeS003G030082P06AtanH4 q11EdgeS003G030082P06AtanH3 q11EdgeS003G030082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_dfbe249be0c8566b : q11EdgeS003G030082P06AtanH2 = N3.frac (8086366566427595070995754248146707422056622943909089796517116903077) (((385 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G030082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P06AtanH2_exact : hsum (-q11EdgeS003G030082P06AtanDown ^ 2) 2 4 = q11EdgeS003G030082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G030082P06AtanDown = N3.frac (4306670763) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4306670763 : Int) * (4306670763 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (18547413060879002169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanDown) = N3.frac (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P06AtanDown ^ 2) = (q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanDown) := pow_two q11EdgeS003G030082P06AtanDown
  have hBridge8 : (q11EdgeS003G030082P06AtanDown ^ 2) = N3.frac (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P06AtanDown ^ 2)) = N3.frac (-18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P06AtanH2 = N3.frac (8086366566427595070995754248146707422056622943909089796517116903077) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_dfbe249be0c8566b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P06AtanH3 = N3.frac (244561243952081966782895302506150276930159831) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_95a32c821e694922
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-18547413060879002169 : Int) * (244561243952081966782895302506150276930159831 : Int) * (((77 * 2 ^ 216 : Nat) : Int) : Int) = (-4535978410261660948786776699183173299659880386638354012965673439 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P06AtanDown ^ 2)) * q11EdgeS003G030082P06AtanH3) = N3.frac (-4535978410261660948786776699183173299659880386638354012965673439) (((77 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 216 : Nat) : Int) + (-4535978410261660948786776699183173299659880386638354012965673439 : Int) * 5) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (8086366566427595070995754248146707422056622943909089796517116903077 : Int) * 5 * ((77 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082P06AtanDown ^ 2)) * q11EdgeS003G030082P06AtanH3)) = N3.frac (8086366566427595070995754248146707422056622943909089796517116903077) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (8086366566427595070995754248146707422056622943909089796517116903077 : Int) * ((385 * 2 ^ 216 : Nat) : Int) = (8086366566427595070995754248146707422056622943909089796517116903077 : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082P06AtanDown ^ 2)) * q11EdgeS003G030082P06AtanH3)) = q11EdgeS003G030082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P06AtanDown ^ 2) 2 3 q11EdgeS003G030082P06AtanH3 q11EdgeS003G030082P06AtanH2 q11EdgeS003G030082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f2cf73e94c942cb8 : q11EdgeS003G030082P06AtanH1 = N3.frac (191019502475160213825475973881939566341646326475468217405919194388371512094658195842904521) (((1155 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G030082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P06AtanH1_exact : hsum (-q11EdgeS003G030082P06AtanDown ^ 2) 1 5 = q11EdgeS003G030082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G030082P06AtanDown = N3.frac (4306670763) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4306670763 : Int) * (4306670763 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (18547413060879002169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanDown) = N3.frac (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P06AtanDown ^ 2) = (q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanDown) := pow_two q11EdgeS003G030082P06AtanDown
  have hBridge8 : (q11EdgeS003G030082P06AtanDown ^ 2) = N3.frac (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P06AtanDown ^ 2)) = N3.frac (-18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P06AtanH1 = N3.frac (191019502475160213825475973881939566341646326475468217405919194388371512094658195842904521) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_f2cf73e94c942cb8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P06AtanH2 = N3.frac (8086366566427595070995754248146707422056622943909089796517116903077) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_dfbe249be0c8566b
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-18547413060879002169 : Int) * (8086366566427595070995754248146707422056622943909089796517116903077 : Int) * (((385 * 2 ^ 288 : Nat) : Int) : Int) = (-149981180869214468115397218195485699009763860503551269553145571831631418389051245774013 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P06AtanDown ^ 2)) * q11EdgeS003G030082P06AtanH2) = N3.frac (-149981180869214468115397218195485699009763860503551269553145571831631418389051245774013) (((385 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 288 : Nat) : Int) + (-149981180869214468115397218195485699009763860503551269553145571831631418389051245774013 : Int) * 3) * (((1155 * 2 ^ 288 : Nat) : Int) : Int) = (191019502475160213825475973881939566341646326475468217405919194388371512094658195842904521 : Int) * 3 * ((385 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082P06AtanDown ^ 2)) * q11EdgeS003G030082P06AtanH2)) = N3.frac (191019502475160213825475973881939566341646326475468217405919194388371512094658195842904521) (((1155 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (191019502475160213825475973881939566341646326475468217405919194388371512094658195842904521 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) = (191019502475160213825475973881939566341646326475468217405919194388371512094658195842904521 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082P06AtanDown ^ 2)) * q11EdgeS003G030082P06AtanH2)) = q11EdgeS003G030082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P06AtanDown ^ 2) 1 4 q11EdgeS003G030082P06AtanH2 q11EdgeS003G030082P06AtanH1 q11EdgeS003G030082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c202138502dbc1eb : q11EdgeS003G030082P06AtanH0 = N3.frac (903007921829562327593284698985471688213172648087598700388596262814669165662170076545083534608606622628221997077) (((385 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G030082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P06AtanH0_exact : hsum (-q11EdgeS003G030082P06AtanDown ^ 2) 0 6 = q11EdgeS003G030082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G030082P06AtanDown = N3.frac (4306670763) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4306670763 : Int) * (4306670763 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (18547413060879002169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanDown) = N3.frac (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P06AtanDown ^ 2) = (q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanDown) := pow_two q11EdgeS003G030082P06AtanDown
  have hBridge8 : (q11EdgeS003G030082P06AtanDown ^ 2) = N3.frac (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P06AtanDown ^ 2)) = N3.frac (-18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P06AtanH0 = N3.frac (903007921829562327593284698985471688213172648087598700388596262814669165662170076545083534608606622628221997077) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_c202138502dbc1eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P06AtanH1 = N3.frac (191019502475160213825475973881939566341646326475468217405919194388371512094658195842904521) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_f2cf73e94c942cb8
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-18547413060879002169 : Int) * (191019502475160213825475973881939566341646326475468217405919194388371512094658195842904521 : Int) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (-1180972538363465144165330778423067326465133242104449833710761225231309006954174188440579769529328039072968683 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P06AtanDown ^ 2)) * q11EdgeS003G030082P06AtanH1) = N3.frac (-1180972538363465144165330778423067326465133242104449833710761225231309006954174188440579769529328039072968683) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 360 : Nat) : Int) + (-1180972538363465144165330778423067326465133242104449833710761225231309006954174188440579769529328039072968683 : Int) * 1) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (903007921829562327593284698985471688213172648087598700388596262814669165662170076545083534608606622628221997077 : Int) * 1 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082P06AtanDown ^ 2)) * q11EdgeS003G030082P06AtanH1)) = N3.frac (903007921829562327593284698985471688213172648087598700388596262814669165662170076545083534608606622628221997077) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (903007921829562327593284698985471688213172648087598700388596262814669165662170076545083534608606622628221997077 : Int) * ((385 * 2 ^ 360 : Nat) : Int) = (903007921829562327593284698985471688213172648087598700388596262814669165662170076545083534608606622628221997077 : Int) * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082P06AtanDown ^ 2)) * q11EdgeS003G030082P06AtanH1)) = q11EdgeS003G030082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P06AtanDown ^ 2) 0 5 q11EdgeS003G030082P06AtanH1 q11EdgeS003G030082P06AtanH0 q11EdgeS003G030082P06AtanH1_exact hBridge33
theorem q11EdgeS003G030082P06AtanP0_exact : (q11EdgeS003G030082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G030082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G030082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7a10786a45d936fd : q11EdgeS003G030082P06AtanP1 = N3.frac (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G030082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P06AtanP1_exact : (q11EdgeS003G030082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G030082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G030082P06AtanP1 = N3.frac (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_7a10786a45d936fd
  have hBridge2 : q11EdgeS003G030082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082P06AtanDown = N3.frac (4306670763) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4306670763 : Int) * (4306670763 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (18547413060879002169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanDown) = N3.frac (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P06AtanDown ^ 2) = (q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanDown) := pow_two q11EdgeS003G030082P06AtanDown
  have hBridge10 : (q11EdgeS003G030082P06AtanDown ^ 2) = N3.frac (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (18547413060879002169 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (18547413060879002169 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P06AtanP0 * (q11EdgeS003G030082P06AtanDown ^ 2)) = N3.frac (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18547413060879002169 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (18547413060879002169 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P06AtanP0 * (q11EdgeS003G030082P06AtanDown ^ 2)) = q11EdgeS003G030082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P06AtanDown ^ 2) 0 q11EdgeS003G030082P06AtanP0 q11EdgeS003G030082P06AtanP1 q11EdgeS003G030082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c0cf3182fcf32f9e : q11EdgeS003G030082P06AtanP2 = N3.frac (344006531250864996218930499093106704561) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G030082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P06AtanP2_exact : (q11EdgeS003G030082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G030082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G030082P06AtanP2 = N3.frac (344006531250864996218930499093106704561) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_c0cf3182fcf32f9e
  have hBridge2 : q11EdgeS003G030082P06AtanP1 = N3.frac (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_7a10786a45d936fd
  have hBridge3 : q11EdgeS003G030082P06AtanDown = N3.frac (4306670763) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4306670763 : Int) * (4306670763 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (18547413060879002169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanDown) = N3.frac (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P06AtanDown ^ 2) = (q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanDown) := pow_two q11EdgeS003G030082P06AtanDown
  have hBridge10 : (q11EdgeS003G030082P06AtanDown ^ 2) = N3.frac (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18547413060879002169 : Int) * (18547413060879002169 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (344006531250864996218930499093106704561 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P06AtanP1 * (q11EdgeS003G030082P06AtanDown ^ 2)) = N3.frac (344006531250864996218930499093106704561) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (344006531250864996218930499093106704561 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (344006531250864996218930499093106704561 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P06AtanP1 * (q11EdgeS003G030082P06AtanDown ^ 2)) = q11EdgeS003G030082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P06AtanDown ^ 2) 1 q11EdgeS003G030082P06AtanP1 q11EdgeS003G030082P06AtanP2 q11EdgeS003G030082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_04ff65ded9c98f2b : q11EdgeS003G030082P06AtanP3 = N3.frac (6380431230749974054287518772914422155711346292917561192809) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G030082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P06AtanP3_exact : (q11EdgeS003G030082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G030082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G030082P06AtanP3 = N3.frac (6380431230749974054287518772914422155711346292917561192809) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_04ff65ded9c98f2b
  have hBridge2 : q11EdgeS003G030082P06AtanP2 = N3.frac (344006531250864996218930499093106704561) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_c0cf3182fcf32f9e
  have hBridge3 : q11EdgeS003G030082P06AtanDown = N3.frac (4306670763) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4306670763 : Int) * (4306670763 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (18547413060879002169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanDown) = N3.frac (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P06AtanDown ^ 2) = (q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanDown) := pow_two q11EdgeS003G030082P06AtanDown
  have hBridge10 : (q11EdgeS003G030082P06AtanDown ^ 2) = N3.frac (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (344006531250864996218930499093106704561 : Int) * (18547413060879002169 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (6380431230749974054287518772914422155711346292917561192809 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P06AtanP2 * (q11EdgeS003G030082P06AtanDown ^ 2)) = N3.frac (6380431230749974054287518772914422155711346292917561192809) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6380431230749974054287518772914422155711346292917561192809 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (6380431230749974054287518772914422155711346292917561192809 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P06AtanP2 * (q11EdgeS003G030082P06AtanDown ^ 2)) = q11EdgeS003G030082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P06AtanDown ^ 2) 2 q11EdgeS003G030082P06AtanP2 q11EdgeS003G030082P06AtanP3 q11EdgeS003G030082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b8b250eb6be29377 : q11EdgeS003G030082P06AtanP4 = N3.frac (118340493543252355260138041374160580504213973349693689100239470312209338202721) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G030082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P06AtanP4_exact : (q11EdgeS003G030082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G030082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G030082P06AtanP4 = N3.frac (118340493543252355260138041374160580504213973349693689100239470312209338202721) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_b8b250eb6be29377
  have hBridge2 : q11EdgeS003G030082P06AtanP3 = N3.frac (6380431230749974054287518772914422155711346292917561192809) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_04ff65ded9c98f2b
  have hBridge3 : q11EdgeS003G030082P06AtanDown = N3.frac (4306670763) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4306670763 : Int) * (4306670763 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (18547413060879002169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanDown) = N3.frac (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P06AtanDown ^ 2) = (q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanDown) := pow_two q11EdgeS003G030082P06AtanDown
  have hBridge10 : (q11EdgeS003G030082P06AtanDown ^ 2) = N3.frac (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6380431230749974054287518772914422155711346292917561192809 : Int) * (18547413060879002169 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (118340493543252355260138041374160580504213973349693689100239470312209338202721 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P06AtanP3 * (q11EdgeS003G030082P06AtanDown ^ 2)) = N3.frac (118340493543252355260138041374160580504213973349693689100239470312209338202721) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (118340493543252355260138041374160580504213973349693689100239470312209338202721 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (118340493543252355260138041374160580504213973349693689100239470312209338202721 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P06AtanP3 * (q11EdgeS003G030082P06AtanDown ^ 2)) = q11EdgeS003G030082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P06AtanDown ^ 2) 3 q11EdgeS003G030082P06AtanP3 q11EdgeS003G030082P06AtanP4 q11EdgeS003G030082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3df21683d51f1ce1 : q11EdgeS003G030082P06AtanP5 = N3.frac (2194910015574985959332693321573946194988338525158103872431850149000875909658947518398506320701849) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G030082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P06AtanP5_exact : (q11EdgeS003G030082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G030082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G030082P06AtanP5 = N3.frac (2194910015574985959332693321573946194988338525158103872431850149000875909658947518398506320701849) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_3df21683d51f1ce1
  have hBridge2 : q11EdgeS003G030082P06AtanP4 = N3.frac (118340493543252355260138041374160580504213973349693689100239470312209338202721) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_b8b250eb6be29377
  have hBridge3 : q11EdgeS003G030082P06AtanDown = N3.frac (4306670763) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4306670763 : Int) * (4306670763 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (18547413060879002169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanDown) = N3.frac (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P06AtanDown ^ 2) = (q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanDown) := pow_two q11EdgeS003G030082P06AtanDown
  have hBridge10 : (q11EdgeS003G030082P06AtanDown ^ 2) = N3.frac (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (118340493543252355260138041374160580504213973349693689100239470312209338202721 : Int) * (18547413060879002169 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (2194910015574985959332693321573946194988338525158103872431850149000875909658947518398506320701849 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P06AtanP4 * (q11EdgeS003G030082P06AtanDown ^ 2)) = N3.frac (2194910015574985959332693321573946194988338525158103872431850149000875909658947518398506320701849) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2194910015574985959332693321573946194988338525158103872431850149000875909658947518398506320701849 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (2194910015574985959332693321573946194988338525158103872431850149000875909658947518398506320701849 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P06AtanP4 * (q11EdgeS003G030082P06AtanDown ^ 2)) = q11EdgeS003G030082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P06AtanDown ^ 2) 4 q11EdgeS003G030082P06AtanP4 q11EdgeS003G030082P06AtanP5 q11EdgeS003G030082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f07161242a98d7c0 : q11EdgeS003G030082P06AtanP6 = N3.frac (40709902690329628655894061437933372634939329708502600821699305785336687383902486456089109336007476971005074873310481) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS003G030082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P06AtanP6_exact : (q11EdgeS003G030082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G030082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G030082P06AtanP6 = N3.frac (40709902690329628655894061437933372634939329708502600821699305785336687383902486456089109336007476971005074873310481) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_f07161242a98d7c0
  have hBridge2 : q11EdgeS003G030082P06AtanP5 = N3.frac (2194910015574985959332693321573946194988338525158103872431850149000875909658947518398506320701849) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_3df21683d51f1ce1
  have hBridge3 : q11EdgeS003G030082P06AtanDown = N3.frac (4306670763) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4306670763 : Int) * (4306670763 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (18547413060879002169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanDown) = N3.frac (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P06AtanDown ^ 2) = (q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanDown) := pow_two q11EdgeS003G030082P06AtanDown
  have hBridge10 : (q11EdgeS003G030082P06AtanDown ^ 2) = N3.frac (18547413060879002169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2194910015574985959332693321573946194988338525158103872431850149000875909658947518398506320701849 : Int) * (18547413060879002169 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (40709902690329628655894061437933372634939329708502600821699305785336687383902486456089109336007476971005074873310481 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P06AtanP5 * (q11EdgeS003G030082P06AtanDown ^ 2)) = N3.frac (40709902690329628655894061437933372634939329708502600821699305785336687383902486456089109336007476971005074873310481) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40709902690329628655894061437933372634939329708502600821699305785336687383902486456089109336007476971005074873310481 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (40709902690329628655894061437933372634939329708502600821699305785336687383902486456089109336007476971005074873310481 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P06AtanP5 * (q11EdgeS003G030082P06AtanDown ^ 2)) = q11EdgeS003G030082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P06AtanDown ^ 2) 5 q11EdgeS003G030082P06AtanP5 q11EdgeS003G030082P06AtanP6 q11EdgeS003G030082P06AtanP5_exact hBridge19
def q11EdgeS003G030082P06AtanSeries : QI := ⟨((238746092548070079848396531102115947365753760240334022283003889054074975214380531034280140478349166520354843459040646322002041617878369412249893 : Rat) / (5005 * 2 ^ 468)), ((238746092551539517802758915078757453152838149180773067209230201051363908359200252337496493532500287346679533178318056800700602601506082335819483 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS003G030082P06AtanShifted : QI := ⟨((111887621143424376046901809059450712825718528886413462332370816676423166045193765495134299069430782137459128154546169542297576182332003571785129682941624491541 : Rat) / (477313995361328125 * 2 ^ 468)), ((111887621143755247434573419114871881973080237816414775262935362734120827065550967759237968584668665913001390006074499036521952538781549687959432558856926355947 : Rat) / (477313995361328125 * 2 ^ 468))⟩
def q11EdgeS003G030082P06AtanPositive : QI := ⟨((459541035803306609650161143681733634007545867364994152081360308974562042874661665212658431760884564412048106707330769743583551307926831509019498731599205801493 : Rat) / (477313995361328125 * 2 ^ 468)), ((459541035803637481039651667644704559398507259124235196359144842537379717340873296700211651094626226490714161663270292560623735874696058735472471948090115842539 : Rat) / (477313995361328125 * 2 ^ 468))⟩
def q11EdgeS003G030082P06AtanValue : QI := ⟨((694467602629 : Rat) / 549755813888), ((347233801315 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_f64fe8005039b15b : q11EdgeS003G030082P06AtanSeries.lo = N3.frac (238746092548070079848396531102115947365753760240334022283003889054074975214380531034280140478349166520354843459040646322002041617878369412249893) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G030082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bdb1608fd8014970 : q11EdgeS003G030082P06AtanSeries.hi = N3.frac (238746092551539517802758915078757453152838149180773067209230201051363908359200252337496493532500287346679533178318056800700602601506082335819483) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G030082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P06AtanSeries_exact : atser q11EdgeS003G030082P06AtanRatio = q11EdgeS003G030082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G030082P06AtanRatio q11EdgeS003G030082P06AtanDown q11EdgeS003G030082P06AtanUp q11EdgeS003G030082P06AtanH0 q11EdgeS003G030082P06AtanP6 q11EdgeS003G030082P06AtanSeries
    q11EdgeS003G030082P06AtanDown_exact q11EdgeS003G030082P06AtanUp_exact q11EdgeS003G030082P06AtanH0_exact q11EdgeS003G030082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P06AtanDown = N3.frac (4306670763) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G030082P06AtanUp = N3.frac (68906732209) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G030082P06AtanH0 = N3.frac (903007921829562327593284698985471688213172648087598700388596262814669165662170076545083534608606622628221997077) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_c202138502dbc1eb
  have hBridge7 : q11EdgeS003G030082P06AtanP6 = N3.frac (40709902690329628655894061437933372634939329708502600821699305785336687383902486456089109336007476971005074873310481) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_f07161242a98d7c0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (4306670763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4306670763 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G030082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (4306670763 : Int) * (903007921829562327593284698985471688213172648087598700388596262814669165662170076545083534608606622628221997077 : Int) * (((385 * 2 ^ 396 : Nat) : Int) : Int) = (3888957815700765545332227368255986681391922354990149185840364263674999783274871403790183309891584789841137893484987359751 : Int) * 68719476736 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanH0) = N3.frac (3888957815700765545332227368255986681391922354990149185840364263674999783274871403790183309891584789841137893484987359751) (((385 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4306670763 : Int) * (40709902690329628655894061437933372634939329708502600821699305785336687383902486456089109336007476971005074873310481 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (175324147681017654564985942020073395068877483534425463468272176203106265667523795263442450500093744220423354681512177544167003 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanP6) = N3.frac (175324147681017654564985942020073395068877483534425463468272176203106265667523795263442450500093744220423354681512177544167003) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (175324147681017654564985942020073395068877483534425463468272176203106265667523795263442450500093744220423354681512177544167003 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (175324147681017654564985942020073395068877483534425463468272176203106265667523795263442450500093744220423354681512177544167003 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanP6) / (13 : Rat)) = N3.frac (175324147681017654564985942020073395068877483534425463468272176203106265667523795263442450500093744220423354681512177544167003) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((3888957815700765545332227368255986681391922354990149185840364263674999783274871403790183309891584789841137893484987359751 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (175324147681017654564985942020073395068877483534425463468272176203106265667523795263442450500093744220423354681512177544167003 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (238746092548070079848396531102115947365753760240334022283003889054074975214380531034280140478349166520354843459040646322002041617878369412249893 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanH0) - ((q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanP6) / (13 : Rat))) = N3.frac (238746092548070079848396531102115947365753760240334022283003889054074975214380531034280140478349166520354843459040646322002041617878369412249893) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((3888957815700765545332227368255986681391922354990149185840364263674999783274871403790183309891584789841137893484987359751 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (175324147681017654564985942020073395068877483534425463468272176203106265667523795263442450500093744220423354681512177544167003 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (238746092548070214847990245485709962404929115696848225318666210561681845783956207426104704471671519371041728531223696047985146382255078420842203 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanH0) + ((q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanP6) / (13 : Rat))) = N3.frac (238746092548070214847990245485709962404929115696848225318666210561681845783956207426104704471671519371041728531223696047985146382255078420842203) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((68906732209 : Int) * 68719476736 - (4306670763 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS003G030082P06AtanUp - q11EdgeS003G030082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((238746092548070214847990245485709962404929115696848225318666210561681845783956207426104704471671519371041728531223696047985146382255078420842203 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 468 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (238746092551539517802758915078757453152838149180773067209230201051363908359200252337496493532500287346679533178318056800700602601506082335819483 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanH0) + ((q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G030082P06AtanUp - q11EdgeS003G030082P06AtanDown)) = N3.frac (238746092551539517802758915078757453152838149180773067209230201051363908359200252337496493532500287346679533178318056800700602601506082335819483) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G030082P06AtanSeries.lo = N3.frac (238746092548070079848396531102115947365753760240334022283003889054074975214380531034280140478349166520354843459040646322002041617878369412249893) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f64fe8005039b15b
  have hBridge52 : q11EdgeS003G030082P06AtanSeries.hi = N3.frac (238746092551539517802758915078757453152838149180773067209230201051363908359200252337496493532500287346679533178318056800700602601506082335819483) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bdb1608fd8014970
  have hInt53 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (238746092548070079848396531102115947365753760240334022283003889054074975214380531034280140478349166520354843459040646322002041617878369412249893 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (238746092548070079848396531102115947365753760240334022283003889054074975214380531034280140478349166520354843459040646322002041617878369412249893 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanH0) - ((q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanP6) / (13 : Rat))) = q11EdgeS003G030082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (238746092551539517802758915078757453152838149180773067209230201051363908359200252337496493532500287346679533178318056800700602601506082335819483 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (238746092551539517802758915078757453152838149180773067209230201051363908359200252337496493532500287346679533178318056800700602601506082335819483 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanH0) + ((q11EdgeS003G030082P06AtanDown * q11EdgeS003G030082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G030082P06AtanUp - q11EdgeS003G030082P06AtanDown)) = q11EdgeS003G030082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a6a8766dd2d7c7cb : q11EdgeS003G030082P06AtanShifted.lo = N3.frac (111887621143424376046901809059450712825718528886413462332370816676423166045193765495134299069430782137459128154546169542297576182332003571785129682941624491541) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G030082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3980da7a3abdfd7d : q11EdgeS003G030082P06AtanShifted.hi = N3.frac (111887621143755247434573419114871881973080237816414775262935362734120827065550967759237968584668665913001390006074499036521952538781549687959432558856926355947) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G030082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P06AtanShifted_exact : atanS q11EdgeS003G030082P06AtanReduced = q11EdgeS003G030082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G030082P06AtanReduced q11EdgeS003G030082P06AtanRatio q11EdgeS003G030082P06AtanIndex q11EdgeS003G030082P06AtanSeries q11EdgeS003G030082P06AtanShifted
    q11EdgeS003G030082P06AtanIndex_exact q11EdgeS003G030082P06AtanRatio_exact q11EdgeS003G030082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G030082P06AtanSeries.lo = N3.frac (238746092548070079848396531102115947365753760240334022283003889054074975214380531034280140478349166520354843459040646322002041617878369412249893) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f64fe8005039b15b
  have hBridge9 : q11EdgeS003G030082P06AtanSeries.hi = N3.frac (238746092551539517802758915078757453152838149180773067209230201051363908359200252337496493532500287346679533178318056800700602601506082335819483) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bdb1608fd8014970
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (238746092548070079848396531102115947365753760240334022283003889054074975214380531034280140478349166520354843459040646322002041617878369412249893 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) = (111887621143424376046901809059450712825718528886413462332370816676423166045193765495134299069430782137459128154546169542297576182332003571785129682941624491541 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G030082P06AtanSeries.lo) = N3.frac (111887621143424376046901809059450712825718528886413462332370816676423166045193765495134299069430782137459128154546169542297576182332003571785129682941624491541) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (238746092551539517802758915078757453152838149180773067209230201051363908359200252337496493532500287346679533178318056800700602601506082335819483 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) = (111887621143755247434573419114871881973080237816414775262935362734120827065550967759237968584668665913001390006074499036521952538781549687959432558856926355947 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G030082P06AtanSeries.hi) = N3.frac (111887621143755247434573419114871881973080237816414775262935362734120827065550967759237968584668665913001390006074499036521952538781549687959432558856926355947) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G030082P06AtanShifted.lo = N3.frac (111887621143424376046901809059450712825718528886413462332370816676423166045193765495134299069430782137459128154546169542297576182332003571785129682941624491541) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a6a8766dd2d7c7cb
  have hBridge21 : q11EdgeS003G030082P06AtanShifted.hi = N3.frac (111887621143755247434573419114871881973080237816414775262935362734120827065550967759237968584668665913001390006074499036521952538781549687959432558856926355947) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3980da7a3abdfd7d
  have hInt22 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (111887621143424376046901809059450712825718528886413462332370816676423166045193765495134299069430782137459128154546169542297576182332003571785129682941624491541 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (111887621143424376046901809059450712825718528886413462332370816676423166045193765495134299069430782137459128154546169542297576182332003571785129682941624491541 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G030082P06AtanSeries.lo) = q11EdgeS003G030082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (111887621143755247434573419114871881973080237816414775262935362734120827065550967759237968584668665913001390006074499036521952538781549687959432558856926355947 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (111887621143755247434573419114871881973080237816414775262935362734120827065550967759237968584668665913001390006074499036521952538781549687959432558856926355947 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G030082P06AtanSeries.hi) = q11EdgeS003G030082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G030082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c26ade5a80e1f1e7 : q11EdgeS003G030082P06AtanPositive.lo = N3.frac (459541035803306609650161143681733634007545867364994152081360308974562042874661665212658431760884564412048106707330769743583551307926831509019498731599205801493) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G030082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4b1d58c62d5d50cd : q11EdgeS003G030082P06AtanPositive.hi = N3.frac (459541035803637481039651667644704559398507259124235196359144842537379717340873296700211651094626226490714161663270292560623735874696058735472471948090115842539) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G030082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P06AtanPositive_exact : atanP q11EdgeS003G030082P06AtanMagnitude = q11EdgeS003G030082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G030082P06AtanMagnitude q11EdgeS003G030082P06AtanReduced q11EdgeS003G030082P06AtanShifted q11EdgeS003G030082P06AtanPositive
    q11EdgeS003G030082P06AtanReduced_exact q11EdgeS003G030082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P06AtanMagnitude = N3.frac (138870887087810827) (44111930078125000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (44111930078125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44111930078124999 rfl
  have hInt7 : (1 : Int) * 44111930078125000 < (138870887087810827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94758957009685826 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G030082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G030082P06AtanShifted.lo = N3.frac (111887621143424376046901809059450712825718528886413462332370816676423166045193765495134299069430782137459128154546169542297576182332003571785129682941624491541) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a6a8766dd2d7c7cb
  have hBridge24 : q11EdgeS003G030082P06AtanShifted.hi = N3.frac (111887621143755247434573419114871881973080237816414775262935362734120827065550967759237968584668665913001390006074499036521952538781549687959432558856926355947) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3980da7a3abdfd7d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) - (111887621143755247434573419114871881973080237816414775262935362734120827065550967759237968584668665913001390006074499036521952538781549687959432558856926355947 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) = (459541035803306609650161143681733634007545867364994152081360308974562042874661665212658431760884564412048106707330769743583551307926831509019498731599205801493 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G030082P06AtanShifted.hi) = N3.frac (459541035803306609650161143681733634007545867364994152081360308974562042874661665212658431760884564412048106707330769743583551307926831509019498731599205801493) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) - (111887621143424376046901809059450712825718528886413462332370816676423166045193765495134299069430782137459128154546169542297576182332003571785129682941624491541 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) = (459541035803637481039651667644704559398507259124235196359144842537379717340873296700211651094626226490714161663270292560623735874696058735472471948090115842539 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G030082P06AtanShifted.lo) = N3.frac (459541035803637481039651667644704559398507259124235196359144842537379717340873296700211651094626226490714161663270292560623735874696058735472471948090115842539) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G030082P06AtanPositive.lo = N3.frac (459541035803306609650161143681733634007545867364994152081360308974562042874661665212658431760884564412048106707330769743583551307926831509019498731599205801493) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c26ade5a80e1f1e7
  have hBridge46 : q11EdgeS003G030082P06AtanPositive.hi = N3.frac (459541035803637481039651667644704559398507259124235196359144842537379717340873296700211651094626226490714161663270292560623735874696058735472471948090115842539) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4b1d58c62d5d50cd
  have hInt47 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (459541035803306609650161143681733634007545867364994152081360308974562042874661665212658431760884564412048106707330769743583551307926831509019498731599205801493 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (459541035803306609650161143681733634007545867364994152081360308974562042874661665212658431760884564412048106707330769743583551307926831509019498731599205801493 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G030082P06AtanShifted.hi) = q11EdgeS003G030082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (459541035803637481039651667644704559398507259124235196359144842537379717340873296700211651094626226490714161663270292560623735874696058735472471948090115842539 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (459541035803637481039651667644704559398507259124235196359144842537379717340873296700211651094626226490714161663270292560623735874696058735472471948090115842539 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G030082P06AtanShifted.lo) = q11EdgeS003G030082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G030082P06AtanValue_exact : atanI q11EdgeS003G030082P06AtanArgument = q11EdgeS003G030082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G030082P06AtanArgument q11EdgeS003G030082P06AtanMagnitude q11EdgeS003G030082P06AtanPositive q11EdgeS003G030082P06AtanValue
    q11EdgeS003G030082P06AtanMagnitude_exact q11EdgeS003G030082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P06AtanArgument = N3.frac (138870887087810827) (44111930078125000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (44111930078125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44111930078124999 rfl
  have hInt7 : (0 : Int) * 44111930078125000 ≤ (138870887087810827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138870887087810827 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G030082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082P06AtanPositive.lo = N3.frac (459541035803306609650161143681733634007545867364994152081360308974562042874661665212658431760884564412048106707330769743583551307926831509019498731599205801493) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c26ade5a80e1f1e7
  have hBridge10 : q11EdgeS003G030082P06AtanPositive.hi = N3.frac (459541035803637481039651667644704559398507259124235196359144842537379717340873296700211651094626226490714161663270292560623735874696058735472471948090115842539) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4b1d58c62d5d50cd
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1388935205258 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) ≤ (459541035803306609650161143681733634007545867364994152081360308974562042874661665212658431760884564412048106707330769743583551307926831509019498731599205801493 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 112441329270005147451881037330544272654275807389067176912208343574757083682321893924440810745007966290614932416536016697622586455811321480210098428391161069568 rfl
  have hInt13 : (459541035803306609650161143681733634007545867364994152081360308974562042874661665212658431760884564412048106707330769743583551307926831509019498731599205801493 : Int) * 1099511627776 < ((1388935205258 : Int)+1) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 251341452239946101268055528517401996789721693634935512258677501115152880018433766700317810137230698272546709647400205358111481659310313847789901571608838930431 rfl
  have hBridge14 : (rdn q11EdgeS003G030082P06AtanPositive.lo) = N3.frac (1388935205258) 1099511627776 := root129_rdn_cert (1388935205258 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1388935205260 : Int)-1) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) < (459541035803637481039651667644704559398507259124235196359144842537379717340873296700211651094626226490714161663270292560623735874696058735472471948090115842539 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 112455487803286800585240997059607053983831190582027300391888500332069968965862706371131262644615149048789982329146158053794903443616034131061044366461594763263 rfl
  have hInt17 : (459541035803637481039651667644704559398507259124235196359144842537379717340873296700211651094626226490714161663270292560623735874696058735472471948090115842539 : Int) * 1099511627776 ≤ (1388935205260 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 251327293706664448134695568788339215460166310441975388778997344357839994734892954253627358237623515514371659734790064001939164671505601196938955633538405236736 rfl
  have hBridge18 : (rup q11EdgeS003G030082P06AtanPositive.hi) = N3.frac (1388935205260) 1099511627776 := root129_rup_cert (1388935205260 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G030082P06AtanValue.lo = N3.frac (694467602629) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G030082P06AtanValue.hi = N3.frac (347233801315) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1388935205258 : Int) * 549755813888 = (694467602629 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G030082P06AtanPositive.lo) = q11EdgeS003G030082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1388935205260 : Int) * 274877906944 = (347233801315 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G030082P06AtanPositive.hi) = q11EdgeS003G030082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G030082P06 : EV := ⟨⟨((-397960086265 : Rat) / 1099511627776), ((-198980043131 : Rat) / 549755813888)⟩, ⟨((356354983365 : Rat) / 1099511627776), ((178177491683 : Rat) / 549755813888)⟩, ⟨((694467602629 : Rat) / 549755813888), ((347233801315 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G030082P06AtU_exact : edge q11EdgeS003G030082P06U q11EdgeS003G030082Y = q11EdgeS003G030082P06 := by
  refine q11Edge082_exact q11EdgeS003G030082P06U q11EdgeS003G030082Y q11EdgeS003G030082P06LogArgument q11EdgeS003G030082P06AtanArgument q11EdgeS003G030082P06LogValue q11EdgeS003G030082P06AtanValue q11EdgeS003G030082P06
    q11EdgeS003G030082P06LogArgument_exact q11EdgeS003G030082P06AtanArgument_exact q11EdgeS003G030082P06LogValue_exact q11EdgeS003G030082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P06U = N3.frac (416612661263432481) (316118710728845000) := rfl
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
  have hInt18 : (0 : Int) * 316118710728845000 ≤ (416612661263432481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 416612661263432481 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G030082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63223742145769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63223742145768 rfl
  have hInt22 : (0 : Int) * 63223742145769 ≤ (26467158046875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26467158046875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G030082P06LogValue.lo = N3.frac (356354983365) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G030082P06LogValue.hi = N3.frac (178177491683) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (356354983365 : Int) * (1099511627776 : Int) = (356354983365 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P06LogValue.lo) = N3.frac (356354983365) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (178177491683 : Int) * (549755813888 : Int) = (178177491683 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P06LogValue.hi) = N3.frac (178177491683) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G030082P06AtanValue.lo = N3.frac (694467602629) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G030082P06AtanValue.hi = N3.frac (347233801315) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((356354983365 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-743156644411 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P06LogValue.lo) - (1 : Rat)) = N3.frac (-743156644411) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (416612661263432481 : Int) * (-743156644411 : Int) * (347576198203922841306398720000 : Int) = (-309608467363669086279824513691 : Int) * 316118710728845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P06LogValue.lo) - (1 : Rat))) = N3.frac (-309608467363669086279824513691) (347576198203922841306398720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (34757619820392284130639872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26467158046875 : Int) * (694467602629 : Int) * (34757619820392284130639872 : Int) = (18380583797216127255234375 : Int) * 63223742145769 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G030082Y * q11EdgeS003G030082P06AtanValue.lo) = N3.frac (18380583797216127255234375) (34757619820392284130639872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (34757619820392284130639872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-309608467363669086279824513691 : Int) * 34757619820392284130639872 + (18380583797216127255234375 : Int) * 347576198203922841306398720000) * (347576198203922841306398720000 : Int) = (-125802629391507813727480763691 : Int) * 347576198203922841306398720000 * 34757619820392284130639872 := rfl
  have hBridge57 : ((q11EdgeS003G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P06AtanValue.lo)) = N3.frac (-125802629391507813727480763691) (347576198203922841306398720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((178177491683 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-371578322205 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P06LogValue.hi) - (1 : Rat)) = N3.frac (-371578322205) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (34757619820392284130639872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (416612661263432481 : Int) * (-371578322205 : Int) * (34757619820392284130639872000 : Int) = (-30960846736325247361856108121 : Int) * 316118710728845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P06LogValue.hi) - (1 : Rat))) = N3.frac (-30960846736325247361856108121) (34757619820392284130639872000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (17378809910196142065319936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26467158046875 : Int) * (347233801315 : Int) * (17378809910196142065319936 : Int) = (9190291898621297206640625 : Int) * 63223742145769 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G030082Y * q11EdgeS003G030082P06AtanValue.hi) = N3.frac (9190291898621297206640625) (17378809910196142065319936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (34757619820392284130639872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (17378809910196142065319936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (34757619820392284130639872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-30960846736325247361856108121 : Int) * 17378809910196142065319936 + (9190291898621297206640625 : Int) * 34757619820392284130639872000) * (34757619820392284130639872000 : Int) = (-12580262939082652948574858121 : Int) * 34757619820392284130639872000 * 17378809910196142065319936 := rfl
  have hBridge77 : ((q11EdgeS003G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P06AtanValue.hi)) = N3.frac (-12580262939082652948574858121) (34757619820392284130639872000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (347576198203922841306398720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-397960086265 : Int) * 347576198203922841306398720000 ≤ (-125802629391507813727480763691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136255325172967358066572918784 rfl
  have hInt80 : (-125802629391507813727480763691 : Int) * 1099511627776 < ((-397960086265 : Int)+1) * 347576198203922841306398720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211320873030955483239825801215 rfl
  have hBridge81 : (rdn ((q11EdgeS003G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P06AtanValue.lo))) = N3.frac (-397960086265) 1099511627776 := root129_rdn_cert (-397960086265 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (34757619820392284130639872000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-397960086262 : Int)-1) * 34757619820392284130639872000 < (-12580262939082652948574858121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19018287437021150498315567103 rfl
  have hInt84 : (-12580262939082652948574858121 : Int) * 1099511627776 ≤ (-397960086262 : Int) * 34757619820392284130639872000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15739332383371133632324304896 rfl
  have hBridge85 : (rup ((q11EdgeS003G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P06AtanValue.hi))) = N3.frac (-397960086262) 1099511627776 := root129_rup_cert (-397960086262 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G030082P06.g.lo = N3.frac (-397960086265) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-397960086265 : Int) * 1099511627776 = (-397960086265 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P06AtanValue.lo))) = q11EdgeS003G030082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G030082P06.g.hi = N3.frac (-198980043131) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-397960086262 : Int) * 549755813888 = (-198980043131 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P06AtanValue.hi))) = q11EdgeS003G030082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G030082P06.l.lo = N3.frac (356354983365) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (356354983365 : Int) * 1099511627776 = (356354983365 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P06LogValue.lo) = q11EdgeS003G030082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G030082P06.l.hi = N3.frac (178177491683) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (178177491683 : Int) * 549755813888 = (178177491683 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P06LogValue.hi) = q11EdgeS003G030082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G030082P06.a.lo = N3.frac (694467602629) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (694467602629 : Int) * 549755813888 = (694467602629 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G030082P06AtanValue.lo = q11EdgeS003G030082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G030082P06.a.hi = N3.frac (347233801315) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (347233801315 : Int) * 274877906944 = (347233801315 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G030082P06AtanValue.hi = q11EdgeS003G030082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G030082P06_exact : edge (q11EdgeS003G030082X - pinnedEdge 6) q11EdgeS003G030082Y = q11EdgeS003G030082P06 := by
  rw [q11EdgeS003G030082P06U_exact]
  exact q11EdgeS003G030082P06AtU_exact

end Li2Lean.P0.Q11Data
end
