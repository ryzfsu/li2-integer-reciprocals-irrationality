/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G038.Coordinates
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
def q11EdgeS001G038082P02U : Rat := ((2380046570514168885941 : Rat) / 1254542340027424045000)
def q11EdgeS001G038082P02LogArgument : Rat := ((5694397284488524730014191188009809067455481 : Rat) / 1573876482921484851173882678244162025000000)
def q11EdgeS001G038082P02AtanArgument : Rat := ((2380046570514168885941 : Rat) / 172556097175000000000)
theorem q11EdgeS001G038082P02U_exact : q11EdgeS001G038082X - pinnedEdge 2 = q11EdgeS001G038082P02U := by
  have hBridge1 : q11EdgeS001G038082X = N3.frac (3007317740527880908441) (1254542340027424045000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007317740527880908441 : Int) * 32 - (16 : Int) * 1254542340027424045000) * (1254542340027424045000 : Int) = (2380046570514168885941 : Int) * 1254542340027424045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G038082X - pinnedEdge 2) = N3.frac (2380046570514168885941) (1254542340027424045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G038082P02U = N3.frac (2380046570514168885941) (1254542340027424045000) := rfl
  have hInt9 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2380046570514168885941 : Int) * 1254542340027424045000 = (2380046570514168885941 : Int) * 1254542340027424045000 := rfl
  have hBridge12 : (q11EdgeS001G038082X - pinnedEdge 2) = q11EdgeS001G038082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G038082P02LogArgument_exact : q11EdgeS001G038082P02U ^ 2 + q11EdgeS001G038082Y ^ 2 = q11EdgeS001G038082P02LogArgument := by
  have hBridge1 : q11EdgeS001G038082P02U = N3.frac (2380046570514168885941) (1254542340027424045000) := rfl
  have hInt2 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2380046570514168885941 : Int) * (2380046570514168885941 : Int) * (1573876482921484851173882678244162025000000 : Int) = (5664621677816256687033566188009809067455481 : Int) * 1254542340027424045000 * 1254542340027424045000 := rfl
  have hBridge6 : (q11EdgeS001G038082P02U * q11EdgeS001G038082P02U) = N3.frac (5664621677816256687033566188009809067455481) (1573876482921484851173882678244162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P02U ^ 2) = (q11EdgeS001G038082P02U * q11EdgeS001G038082P02U) := pow_two q11EdgeS001G038082P02U
  have hBridge8 : (q11EdgeS001G038082P02U ^ 2) = N3.frac (5664621677816256687033566188009809067455481) (1573876482921484851173882678244162025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082Y = N3.frac (34511219435000000) (250908468005484809) := rfl
  have hInt10 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62955059316859394046955307129766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34511219435000000 : Int) * (34511219435000000 : Int) * (62955059316859394046955307129766481 : Int) = (1191024266890721719225000000000000 : Int) * 250908468005484809 * 250908468005484809 := rfl
  have hBridge14 : (q11EdgeS001G038082Y * q11EdgeS001G038082Y) = N3.frac (1191024266890721719225000000000000) (62955059316859394046955307129766481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G038082Y ^ 2) = (q11EdgeS001G038082Y * q11EdgeS001G038082Y) := pow_two q11EdgeS001G038082Y
  have hBridge16 : (q11EdgeS001G038082Y ^ 2) = N3.frac (1191024266890721719225000000000000) (62955059316859394046955307129766481) := hBridge15.trans hBridge14
  have hInt17 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62955059316859394046955307129766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((5664621677816256687033566188009809067455481 : Int) * 62955059316859394046955307129766481 + (1191024266890721719225000000000000 : Int) * 1573876482921484851173882678244162025000000) * (1573876482921484851173882678244162025000000 : Int) = (5694397284488524730014191188009809067455481 : Int) * 1573876482921484851173882678244162025000000 * 62955059316859394046955307129766481 := rfl
  have hBridge21 : ((q11EdgeS001G038082P02U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = N3.frac (5694397284488524730014191188009809067455481) (1573876482921484851173882678244162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G038082P02LogArgument = N3.frac (5694397284488524730014191188009809067455481) (1573876482921484851173882678244162025000000) := rfl
  have hInt23 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5694397284488524730014191188009809067455481 : Int) * 1573876482921484851173882678244162025000000 = (5694397284488524730014191188009809067455481 : Int) * 1573876482921484851173882678244162025000000 := rfl
  have hBridge26 : ((q11EdgeS001G038082P02U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = q11EdgeS001G038082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G038082P02AtanArgument_exact : q11EdgeS001G038082P02U / q11EdgeS001G038082Y = q11EdgeS001G038082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G038082P02U = N3.frac (2380046570514168885941) (1254542340027424045000) := rfl
  have hBridge2 : q11EdgeS001G038082Y = N3.frac (34511219435000000) (250908468005484809) := rfl
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (34511219435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2380046570514168885941 : Int) * 250908468005484809 * (172556097175000000000 : Int) = (2380046570514168885941 : Int) * 1254542340027424045000 * (34511219435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G038082P02U / q11EdgeS001G038082Y) = N3.frac (2380046570514168885941) (172556097175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G038082P02AtanArgument = N3.frac (2380046570514168885941) (172556097175000000000) := rfl
  have hInt10 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2380046570514168885941 : Int) * 172556097175000000000 = (2380046570514168885941 : Int) * 172556097175000000000 := rfl
  have hBridge13 : (q11EdgeS001G038082P02U / q11EdgeS001G038082Y) = q11EdgeS001G038082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G038082P02LogK : Int := 2
def q11EdgeS001G038082P02LogDown : Rat := ((497263928857 : Rat) / 549755813888)
def q11EdgeS001G038082P02LogUp : Rat := ((994527857715 : Rat) / 1099511627776)
def q11EdgeS001G038082P02LogY : Rat := ((-52491885031 : Rat) / 1047019742745)
theorem q11EdgeS001G038082P02LogK_exact : logRed q11EdgeS001G038082P02LogArgument = q11EdgeS001G038082P02LogK := by
  have hBridge1 : q11EdgeS001G038082P02LogArgument = N3.frac (5694397284488524730014191188009809067455481) (1573876482921484851173882678244162025000000) := rfl
  have hInt2 : (1573876482921484851173882678244162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (468196794857950175710788151275655929342921 : Int) * 5694397284488524730014191188009809067455481 + (-1693969371914393498513865064426312068439910 : Int) * 1573876482921484851173882678244162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G038082P02LogArgument.num = (5694397284488524730014191188009809067455481 : Int) ∧ q11EdgeS001G038082P02LogArgument.den = (1573876482921484851173882678244162025000000 : Nat) := N3.canonical hInt2 (468196794857950175710788151275655929342921) (-1693969371914393498513865064426312068439910) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5694397284488524730014191188009809067455481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5694397284488524730014191188009809067455481 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5694397284488524730014191188009809067455481 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1573876482921484851173882678244162025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1573876482921484851173882678244162025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1573876482921484851173882678244162025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6295505931685939404695530712976648100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5694397284488524730014191188009809067455481 : Int) * 1 * (6295505931685939404695530712976648100000000 : Int) = (5694397284488524730014191188009809067455481 : Int) * 1573876482921484851173882678244162025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G038082P02LogArgument / pow2z (2 : Int)) = N3.frac (5694397284488524730014191188009809067455481) (6295505931685939404695530712976648100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6295505931685939404695530712976648100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6295505931685939404695530712976648099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5694397284488524730014191188009809067455481 : Int) * 3 ≤ (4 : Int) * 6295505931685939404695530712976648100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8098831873278183428739549287877165197633557 rfl
  have hBridge42 : (q11EdgeS001G038082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6295505931685939404695530712976648100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6295505931685939404695530712976648099999999 rfl
  have hInt45 : (2 : Int) * 6295505931685939404695530712976648100000000 ≤ (5694397284488524730014191188009809067455481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4492179990093695380651512138076131002366443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G038082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G038082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G038082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5694397284488524730014191188009809067455481 : Int) - (Nat.log2 1573876482921484851173882678244162025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G038082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G038082P02LogDown_exact : rdn (q11EdgeS001G038082P02LogArgument / pow2z q11EdgeS001G038082P02LogK) = q11EdgeS001G038082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G038082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G038082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G038082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P02LogArgument = N3.frac (5694397284488524730014191188009809067455481) (1573876482921484851173882678244162025000000) := rfl
  have hInt10 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6295505931685939404695530712976648100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5694397284488524730014191188009809067455481 : Int) * 1 * (6295505931685939404695530712976648100000000 : Int) = (5694397284488524730014191188009809067455481 : Int) * 1573876482921484851173882678244162025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P02LogArgument / pow2z q11EdgeS001G038082P02LogK) = N3.frac (5694397284488524730014191188009809067455481) (6295505931685939404695530712976648100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6295505931685939404695530712976648100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (994527857714 : Int) * 6295505931685939404695530712976648100000000 ≤ (5694397284488524730014191188009809067455481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5815033083271644301783566611492057323040256 rfl
  have hInt18 : (5694397284488524730014191188009809067455481 : Int) * 1099511627776 < ((994527857714 : Int)+1) * 6295505931685939404695530712976648100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 480472848414295102911964101484590776959743 rfl
  have hBridge19 : (rdn (q11EdgeS001G038082P02LogArgument / pow2z q11EdgeS001G038082P02LogK)) = N3.frac (994527857714) 1099511627776 := root129_rdn_cert (994527857714 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G038082P02LogDown = N3.frac (497263928857) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (994527857714 : Int) * 549755813888 = (497263928857 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G038082P02LogArgument / pow2z q11EdgeS001G038082P02LogK)) = q11EdgeS001G038082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G038082P02LogUp_exact : rup (q11EdgeS001G038082P02LogArgument / pow2z q11EdgeS001G038082P02LogK) = q11EdgeS001G038082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G038082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G038082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G038082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P02LogArgument = N3.frac (5694397284488524730014191188009809067455481) (1573876482921484851173882678244162025000000) := rfl
  have hInt10 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6295505931685939404695530712976648100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5694397284488524730014191188009809067455481 : Int) * 1 * (6295505931685939404695530712976648100000000 : Int) = (5694397284488524730014191188009809067455481 : Int) * 1573876482921484851173882678244162025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P02LogArgument / pow2z q11EdgeS001G038082P02LogK) = N3.frac (5694397284488524730014191188009809067455481) (6295505931685939404695530712976648100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6295505931685939404695530712976648100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((994527857715 : Int)-1) * 6295505931685939404695530712976648100000000 < (5694397284488524730014191188009809067455481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5815033083271644301783566611492057323040255 rfl
  have hInt18 : (5694397284488524730014191188009809067455481 : Int) * 1099511627776 ≤ (994527857715 : Int) * 6295505931685939404695530712976648100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 480472848414295102911964101484590776959744 rfl
  have hBridge19 : (rup (q11EdgeS001G038082P02LogArgument / pow2z q11EdgeS001G038082P02LogK)) = N3.frac (994527857715) 1099511627776 := root129_rup_cert (994527857715 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G038082P02LogUp = N3.frac (994527857715) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (994527857715 : Int) * 1099511627776 = (994527857715 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G038082P02LogArgument / pow2z q11EdgeS001G038082P02LogK)) = q11EdgeS001G038082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G038082P02LogY_exact : logCoordinate q11EdgeS001G038082P02LogDown = q11EdgeS001G038082P02LogY := by
  have hBridge1 : q11EdgeS001G038082P02LogDown = N3.frac (497263928857) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((497263928857 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-52491885031 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G038082P02LogDown - (1 : Rat)) = N3.frac (-52491885031) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((497263928857 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1047019742745 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G038082P02LogDown + (1 : Rat)) = N3.frac (1047019742745) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-52491885031 : Int) * 549755813888 * (1047019742745 : Int) = (-52491885031 : Int) * 549755813888 * (1047019742745 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G038082P02LogDown - (1 : Rat)) / (q11EdgeS001G038082P02LogDown + (1 : Rat))) = N3.frac (-52491885031) (1047019742745) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G038082P02LogDown = ((q11EdgeS001G038082P02LogDown - (1 : Rat)) / (q11EdgeS001G038082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G038082P02LogDown = N3.frac (-52491885031) (1047019742745) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G038082P02LogY = N3.frac (-52491885031) (1047019742745) := rfl
  have hInt23 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-52491885031 : Int) * 1047019742745 = (-52491885031 : Int) * 1047019742745 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G038082P02LogDown = q11EdgeS001G038082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G038082P02LogH0 : Rat := ((40670774131022672476992836813085597426033159959324597421967612063153304888014155023029162005101157918014057019673872966644 : Rat) / 40636676268402079804899691092204613185864763922798760014639233970261266306780942713640690175453826336672933031507412109375)
def q11EdgeS001G038082P02LogH1 : Rat := ((12374931931252477086798729454663491432266037282341549163669341558321884643353240633599083745815429 : Rat) / 37068792339408955161343679645376214777803687412459424969794721209678380038641194835101456155859375)
def q11EdgeS001G038082P02LogH2 : Rat := ((6774998804557046555352957640144394624280477466279947530031389369550632864 : Rat) / 33814167192868610547482960304807282144172812138310487635915035835455609375)
def q11EdgeS001G038082P02LogH3 : Rat := ((4415103012101867233709113101503342509505050129949 : Rat) / 30845296832928946800140784729480824559542281599375)
def q11EdgeS001G038082P02LogH4 : Rat := ((447538975578623528826812 : Rat) / 4019584586225288593828425)
def q11EdgeS001G038082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082P02LogP1 : Rat := ((2755397994107721870961 : Rat) / 1096250341697805980135025)
def q11EdgeS001G038082P02LogP2 : Rat := ((7592218105932857290323336505951338335063521 : Rat) / 1201764811672556368836653950499252904917231750625)
def q11EdgeS001G038082P02LogP3 : Rat := ((20919582539915722415560264101443525279110396302651839190900313681 : Rat) / 1317435085436439371979855596291192810811927745648460557243442954628140625)
def q11EdgeS001G038082P02LogP4 : Rat := ((57641775768054703043818376173091780046403856120817166206405140294029642149759104917441 : Rat) / 1444238662574374876415987518651021354979364444641276297524469657519936884622384214354602187890625)
def q11EdgeS001G038082P02LogP5 : Rat := ((158826033328105017980452133194949864564588761799732752187032790321417910570424647983117823950505439960330801 : Rat) / 1583247127340340771619468484111868046202523269719432208362567557282906479484971794037948967874824402727516871357431640625)
def q11EdgeS001G038082P02LogP6 : Rat := ((437628933644346747832089353139932517264303131665418512160870840919234462797899020657860519811879111690838390905948481504195769761 : Rat) / 1735635204338918307433734676989397333119235133168604544381716158000795245166670211176968408376841750013016119369325317281735184949373144775390625)
theorem q11EdgeS001G038082P02LogH6_exact : hsum (q11EdgeS001G038082P02LogY ^ 2) 6 0 = q11EdgeS001G038082P02LogH6 := by
  have hBridge1 : q11EdgeS001G038082P02LogY = N3.frac (-52491885031) (1047019742745) := rfl
  have hInt2 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52491885031 : Int) * (-52491885031 : Int) * (1096250341697805980135025 : Int) = (2755397994107721870961 : Int) * 1047019742745 * 1047019742745 := rfl
  have hBridge6 : (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogY) = N3.frac (2755397994107721870961) (1096250341697805980135025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P02LogY ^ 2) = (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogY) := pow_two q11EdgeS001G038082P02LogY
  have hBridge8 : (q11EdgeS001G038082P02LogY ^ 2) = N3.frac (2755397994107721870961) (1096250341697805980135025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G038082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G038082P02LogH5_exact : hsum (q11EdgeS001G038082P02LogY ^ 2) 5 1 = q11EdgeS001G038082P02LogH5 := by
  have hBridge1 : q11EdgeS001G038082P02LogY = N3.frac (-52491885031) (1047019742745) := rfl
  have hInt2 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52491885031 : Int) * (-52491885031 : Int) * (1096250341697805980135025 : Int) = (2755397994107721870961 : Int) * 1047019742745 * 1047019742745 := rfl
  have hBridge6 : (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogY) = N3.frac (2755397994107721870961) (1096250341697805980135025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P02LogY ^ 2) = (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogY) := pow_two q11EdgeS001G038082P02LogY
  have hBridge8 : (q11EdgeS001G038082P02LogY ^ 2) = N3.frac (2755397994107721870961) (1096250341697805980135025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2755397994107721870961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1096250341697805980135025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G038082P02LogY ^ 2) * q11EdgeS001G038082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082P02LogY ^ 2) * q11EdgeS001G038082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082P02LogY ^ 2) * q11EdgeS001G038082P02LogH6)) = q11EdgeS001G038082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P02LogY ^ 2) 5 0 q11EdgeS001G038082P02LogH6 q11EdgeS001G038082P02LogH5 q11EdgeS001G038082P02LogH6_exact hBridge32
theorem q11EdgeS001G038082P02LogH4_exact : hsum (q11EdgeS001G038082P02LogY ^ 2) 4 2 = q11EdgeS001G038082P02LogH4 := by
  have hBridge1 : q11EdgeS001G038082P02LogY = N3.frac (-52491885031) (1047019742745) := rfl
  have hInt2 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52491885031 : Int) * (-52491885031 : Int) * (1096250341697805980135025 : Int) = (2755397994107721870961 : Int) * 1047019742745 * 1047019742745 := rfl
  have hBridge6 : (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogY) = N3.frac (2755397994107721870961) (1096250341697805980135025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P02LogY ^ 2) = (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogY) := pow_two q11EdgeS001G038082P02LogY
  have hBridge8 : (q11EdgeS001G038082P02LogY ^ 2) = N3.frac (2755397994107721870961) (1096250341697805980135025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P02LogH4 = N3.frac (447538975578623528826812) (4019584586225288593828425) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12058753758675865781485275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2755397994107721870961 : Int) * (1 : Int) * (12058753758675865781485275 : Int) = (2755397994107721870961 : Int) * 1096250341697805980135025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G038082P02LogY ^ 2) * q11EdgeS001G038082P02LogH5) = N3.frac (2755397994107721870961) (12058753758675865781485275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12058753758675865781485275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4019584586225288593828425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12058753758675865781485275 + (2755397994107721870961 : Int) * 9) * (4019584586225288593828425 : Int) = (447538975578623528826812 : Int) * 9 * 12058753758675865781485275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082P02LogY ^ 2) * q11EdgeS001G038082P02LogH5)) = N3.frac (447538975578623528826812) (4019584586225288593828425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4019584586225288593828425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4019584586225288593828425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (447538975578623528826812 : Int) * 4019584586225288593828425 = (447538975578623528826812 : Int) * 4019584586225288593828425 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082P02LogY ^ 2) * q11EdgeS001G038082P02LogH5)) = q11EdgeS001G038082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P02LogY ^ 2) 4 1 q11EdgeS001G038082P02LogH5 q11EdgeS001G038082P02LogH4 q11EdgeS001G038082P02LogH5_exact hBridge32
theorem q11EdgeS001G038082P02LogH3_exact : hsum (q11EdgeS001G038082P02LogY ^ 2) 3 3 = q11EdgeS001G038082P02LogH3 := by
  have hBridge1 : q11EdgeS001G038082P02LogY = N3.frac (-52491885031) (1047019742745) := rfl
  have hInt2 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52491885031 : Int) * (-52491885031 : Int) * (1096250341697805980135025 : Int) = (2755397994107721870961 : Int) * 1047019742745 * 1047019742745 := rfl
  have hBridge6 : (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogY) = N3.frac (2755397994107721870961) (1096250341697805980135025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P02LogY ^ 2) = (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogY) := pow_two q11EdgeS001G038082P02LogY
  have hBridge8 : (q11EdgeS001G038082P02LogY ^ 2) = N3.frac (2755397994107721870961) (1096250341697805980135025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P02LogH3 = N3.frac (4415103012101867233709113101503342509505050129949) (30845296832928946800140784729480824559542281599375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P02LogH4 = N3.frac (447538975578623528826812) (4019584586225288593828425) := rfl
  have hInt19 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4019584586225288593828425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4406470976132706685734397818497260651363183085625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2755397994107721870961 : Int) * (447538975578623528826812 : Int) * (4406470976132706685734397818497260651363183085625 : Int) = (1233147995594363996387897572297408305981006332 : Int) * 1096250341697805980135025 * 4019584586225288593828425 := rfl
  have hBridge23 : ((q11EdgeS001G038082P02LogY ^ 2) * q11EdgeS001G038082P02LogH4) = N3.frac (1233147995594363996387897572297408305981006332) (4406470976132706685734397818497260651363183085625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4406470976132706685734397818497260651363183085625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30845296832928946800140784729480824559542281599375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4406470976132706685734397818497260651363183085625 + (1233147995594363996387897572297408305981006332 : Int) * 7) * (30845296832928946800140784729480824559542281599375 : Int) = (4415103012101867233709113101503342509505050129949 : Int) * 7 * 4406470976132706685734397818497260651363183085625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082P02LogY ^ 2) * q11EdgeS001G038082P02LogH4)) = N3.frac (4415103012101867233709113101503342509505050129949) (30845296832928946800140784729480824559542281599375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30845296832928946800140784729480824559542281599375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30845296832928946800140784729480824559542281599375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4415103012101867233709113101503342509505050129949 : Int) * 30845296832928946800140784729480824559542281599375 = (4415103012101867233709113101503342509505050129949 : Int) * 30845296832928946800140784729480824559542281599375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082P02LogY ^ 2) * q11EdgeS001G038082P02LogH4)) = q11EdgeS001G038082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P02LogY ^ 2) 3 2 q11EdgeS001G038082P02LogH4 q11EdgeS001G038082P02LogH3 q11EdgeS001G038082P02LogH4_exact hBridge32
theorem q11EdgeS001G038082P02LogH2_exact : hsum (q11EdgeS001G038082P02LogY ^ 2) 2 4 = q11EdgeS001G038082P02LogH2 := by
  have hBridge1 : q11EdgeS001G038082P02LogY = N3.frac (-52491885031) (1047019742745) := rfl
  have hInt2 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52491885031 : Int) * (-52491885031 : Int) * (1096250341697805980135025 : Int) = (2755397994107721870961 : Int) * 1047019742745 * 1047019742745 := rfl
  have hBridge6 : (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogY) = N3.frac (2755397994107721870961) (1096250341697805980135025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P02LogY ^ 2) = (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogY) := pow_two q11EdgeS001G038082P02LogY
  have hBridge8 : (q11EdgeS001G038082P02LogY ^ 2) = N3.frac (2755397994107721870961) (1096250341697805980135025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P02LogH2 = N3.frac (6774998804557046555352957640144394624280477466279947530031389369550632864) (33814167192868610547482960304807282144172812138310487635915035835455609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P02LogH3 = N3.frac (4415103012101867233709113101503342509505050129949) (30845296832928946800140784729480824559542281599375) := rfl
  have hInt19 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30845296832928946800140784729480824559542281599375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33814167192868610547482960304807282144172812138310487635915035835455609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2755397994107721870961 : Int) * (4415103012101867233709113101503342509505050129949 : Int) * (33814167192868610547482960304807282144172812138310487635915035835455609375 : Int) = (12165365983324445856365579182938195445915038617850002848382202459510989 : Int) * 1096250341697805980135025 * 30845296832928946800140784729480824559542281599375 := rfl
  have hBridge23 : ((q11EdgeS001G038082P02LogY ^ 2) * q11EdgeS001G038082P02LogH3) = N3.frac (12165365983324445856365579182938195445915038617850002848382202459510989) (33814167192868610547482960304807282144172812138310487635915035835455609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33814167192868610547482960304807282144172812138310487635915035835455609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33814167192868610547482960304807282144172812138310487635915035835455609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33814167192868610547482960304807282144172812138310487635915035835455609375 + (12165365983324445856365579182938195445915038617850002848382202459510989 : Int) * 5) * (33814167192868610547482960304807282144172812138310487635915035835455609375 : Int) = (6774998804557046555352957640144394624280477466279947530031389369550632864 : Int) * 5 * 33814167192868610547482960304807282144172812138310487635915035835455609375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082P02LogY ^ 2) * q11EdgeS001G038082P02LogH3)) = N3.frac (6774998804557046555352957640144394624280477466279947530031389369550632864) (33814167192868610547482960304807282144172812138310487635915035835455609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33814167192868610547482960304807282144172812138310487635915035835455609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33814167192868610547482960304807282144172812138310487635915035835455609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6774998804557046555352957640144394624280477466279947530031389369550632864 : Int) * 33814167192868610547482960304807282144172812138310487635915035835455609375 = (6774998804557046555352957640144394624280477466279947530031389369550632864 : Int) * 33814167192868610547482960304807282144172812138310487635915035835455609375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082P02LogY ^ 2) * q11EdgeS001G038082P02LogH3)) = q11EdgeS001G038082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P02LogY ^ 2) 2 3 q11EdgeS001G038082P02LogH3 q11EdgeS001G038082P02LogH2 q11EdgeS001G038082P02LogH3_exact hBridge32
theorem q11EdgeS001G038082P02LogH1_exact : hsum (q11EdgeS001G038082P02LogY ^ 2) 1 5 = q11EdgeS001G038082P02LogH1 := by
  have hBridge1 : q11EdgeS001G038082P02LogY = N3.frac (-52491885031) (1047019742745) := rfl
  have hInt2 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52491885031 : Int) * (-52491885031 : Int) * (1096250341697805980135025 : Int) = (2755397994107721870961 : Int) * 1047019742745 * 1047019742745 := rfl
  have hBridge6 : (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogY) = N3.frac (2755397994107721870961) (1096250341697805980135025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P02LogY ^ 2) = (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogY) := pow_two q11EdgeS001G038082P02LogY
  have hBridge8 : (q11EdgeS001G038082P02LogY ^ 2) = N3.frac (2755397994107721870961) (1096250341697805980135025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P02LogH1 = N3.frac (12374931931252477086798729454663491432266037282341549163669341558321884643353240633599083745815429) (37068792339408955161343679645376214777803687412459424969794721209678380038641194835101456155859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P02LogH2 = N3.frac (6774998804557046555352957640144394624280477466279947530031389369550632864) (33814167192868610547482960304807282144172812138310487635915035835455609375) := rfl
  have hInt19 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33814167192868610547482960304807282144172812138310487635915035835455609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37068792339408955161343679645376214777803687412459424969794721209678380038641194835101456155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2755397994107721870961 : Int) * (6774998804557046555352957640144394624280477466279947530031389369550632864 : Int) * (37068792339408955161343679645376214777803687412459424969794721209678380038641194835101456155859375 : Int) = (18667818116158699684169572871419839664808144855074173737767821762424630472842355231931693862304 : Int) * 1096250341697805980135025 * 33814167192868610547482960304807282144172812138310487635915035835455609375 := rfl
  have hBridge23 : ((q11EdgeS001G038082P02LogY ^ 2) * q11EdgeS001G038082P02LogH2) = N3.frac (18667818116158699684169572871419839664808144855074173737767821762424630472842355231931693862304) (37068792339408955161343679645376214777803687412459424969794721209678380038641194835101456155859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37068792339408955161343679645376214777803687412459424969794721209678380038641194835101456155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37068792339408955161343679645376214777803687412459424969794721209678380038641194835101456155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37068792339408955161343679645376214777803687412459424969794721209678380038641194835101456155859375 + (18667818116158699684169572871419839664808144855074173737767821762424630472842355231931693862304 : Int) * 3) * (37068792339408955161343679645376214777803687412459424969794721209678380038641194835101456155859375 : Int) = (12374931931252477086798729454663491432266037282341549163669341558321884643353240633599083745815429 : Int) * 3 * 37068792339408955161343679645376214777803687412459424969794721209678380038641194835101456155859375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082P02LogY ^ 2) * q11EdgeS001G038082P02LogH2)) = N3.frac (12374931931252477086798729454663491432266037282341549163669341558321884643353240633599083745815429) (37068792339408955161343679645376214777803687412459424969794721209678380038641194835101456155859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37068792339408955161343679645376214777803687412459424969794721209678380038641194835101456155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37068792339408955161343679645376214777803687412459424969794721209678380038641194835101456155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12374931931252477086798729454663491432266037282341549163669341558321884643353240633599083745815429 : Int) * 37068792339408955161343679645376214777803687412459424969794721209678380038641194835101456155859375 = (12374931931252477086798729454663491432266037282341549163669341558321884643353240633599083745815429 : Int) * 37068792339408955161343679645376214777803687412459424969794721209678380038641194835101456155859375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082P02LogY ^ 2) * q11EdgeS001G038082P02LogH2)) = q11EdgeS001G038082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P02LogY ^ 2) 1 4 q11EdgeS001G038082P02LogH2 q11EdgeS001G038082P02LogH1 q11EdgeS001G038082P02LogH2_exact hBridge32
theorem q11EdgeS001G038082P02LogH0_exact : hsum (q11EdgeS001G038082P02LogY ^ 2) 0 6 = q11EdgeS001G038082P02LogH0 := by
  have hBridge1 : q11EdgeS001G038082P02LogY = N3.frac (-52491885031) (1047019742745) := rfl
  have hInt2 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52491885031 : Int) * (-52491885031 : Int) * (1096250341697805980135025 : Int) = (2755397994107721870961 : Int) * 1047019742745 * 1047019742745 := rfl
  have hBridge6 : (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogY) = N3.frac (2755397994107721870961) (1096250341697805980135025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P02LogY ^ 2) = (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogY) := pow_two q11EdgeS001G038082P02LogY
  have hBridge8 : (q11EdgeS001G038082P02LogY ^ 2) = N3.frac (2755397994107721870961) (1096250341697805980135025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P02LogH0 = N3.frac (40670774131022672476992836813085597426033159959324597421967612063153304888014155023029162005101157918014057019673872966644) (40636676268402079804899691092204613185864763922798760014639233970261266306780942713640690175453826336672933031507412109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P02LogH1 = N3.frac (12374931931252477086798729454663491432266037282341549163669341558321884643353240633599083745815429) (37068792339408955161343679645376214777803687412459424969794721209678380038641194835101456155859375) := rfl
  have hInt19 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37068792339408955161343679645376214777803687412459424969794721209678380038641194835101456155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40636676268402079804899691092204613185864763922798760014639233970261266306780942713640690175453826336672933031507412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2755397994107721870961 : Int) * (12374931931252477086798729454663491432266037282341549163669341558321884643353240633599083745815429 : Int) * (40636676268402079804899691092204613185864763922798760014639233970261266306780942713640690175453826336672933031507412109375 : Int) = (34097862620592672093145720880984240168396036525837407328378092892038581233212309388471829647331581341123988166460857269 : Int) * 1096250341697805980135025 * 37068792339408955161343679645376214777803687412459424969794721209678380038641194835101456155859375 := rfl
  have hBridge23 : ((q11EdgeS001G038082P02LogY ^ 2) * q11EdgeS001G038082P02LogH1) = N3.frac (34097862620592672093145720880984240168396036525837407328378092892038581233212309388471829647331581341123988166460857269) (40636676268402079804899691092204613185864763922798760014639233970261266306780942713640690175453826336672933031507412109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40636676268402079804899691092204613185864763922798760014639233970261266306780942713640690175453826336672933031507412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40636676268402079804899691092204613185864763922798760014639233970261266306780942713640690175453826336672933031507412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40636676268402079804899691092204613185864763922798760014639233970261266306780942713640690175453826336672933031507412109375 + (34097862620592672093145720880984240168396036525837407328378092892038581233212309388471829647331581341123988166460857269 : Int) * 1) * (40636676268402079804899691092204613185864763922798760014639233970261266306780942713640690175453826336672933031507412109375 : Int) = (40670774131022672476992836813085597426033159959324597421967612063153304888014155023029162005101157918014057019673872966644 : Int) * 1 * 40636676268402079804899691092204613185864763922798760014639233970261266306780942713640690175453826336672933031507412109375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082P02LogY ^ 2) * q11EdgeS001G038082P02LogH1)) = N3.frac (40670774131022672476992836813085597426033159959324597421967612063153304888014155023029162005101157918014057019673872966644) (40636676268402079804899691092204613185864763922798760014639233970261266306780942713640690175453826336672933031507412109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40636676268402079804899691092204613185864763922798760014639233970261266306780942713640690175453826336672933031507412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40636676268402079804899691092204613185864763922798760014639233970261266306780942713640690175453826336672933031507412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40670774131022672476992836813085597426033159959324597421967612063153304888014155023029162005101157918014057019673872966644 : Int) * 40636676268402079804899691092204613185864763922798760014639233970261266306780942713640690175453826336672933031507412109375 = (40670774131022672476992836813085597426033159959324597421967612063153304888014155023029162005101157918014057019673872966644 : Int) * 40636676268402079804899691092204613185864763922798760014639233970261266306780942713640690175453826336672933031507412109375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082P02LogY ^ 2) * q11EdgeS001G038082P02LogH1)) = q11EdgeS001G038082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P02LogY ^ 2) 0 5 q11EdgeS001G038082P02LogH1 q11EdgeS001G038082P02LogH0 q11EdgeS001G038082P02LogH1_exact hBridge32
theorem q11EdgeS001G038082P02LogP0_exact : (q11EdgeS001G038082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G038082P02LogP0 := by
  have hBridge1 : q11EdgeS001G038082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G038082P02LogP1_exact : (q11EdgeS001G038082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G038082P02LogP1 := by
  have hBridge1 : q11EdgeS001G038082P02LogP1 = N3.frac (2755397994107721870961) (1096250341697805980135025) := rfl
  have hBridge2 : q11EdgeS001G038082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082P02LogY = N3.frac (-52491885031) (1047019742745) := rfl
  have hInt4 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52491885031 : Int) * (-52491885031 : Int) * (1096250341697805980135025 : Int) = (2755397994107721870961 : Int) * 1047019742745 * 1047019742745 := rfl
  have hBridge8 : (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogY) = N3.frac (2755397994107721870961) (1096250341697805980135025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P02LogY ^ 2) = (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogY) := pow_two q11EdgeS001G038082P02LogY
  have hBridge10 : (q11EdgeS001G038082P02LogY ^ 2) = N3.frac (2755397994107721870961) (1096250341697805980135025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2755397994107721870961 : Int) * (1096250341697805980135025 : Int) = (2755397994107721870961 : Int) * 1 * 1096250341697805980135025 := rfl
  have hBridge15 : (q11EdgeS001G038082P02LogP0 * (q11EdgeS001G038082P02LogY ^ 2)) = N3.frac (2755397994107721870961) (1096250341697805980135025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2755397994107721870961 : Int) * 1096250341697805980135025 = (2755397994107721870961 : Int) * 1096250341697805980135025 := rfl
  have hBridge19 : (q11EdgeS001G038082P02LogP0 * (q11EdgeS001G038082P02LogY ^ 2)) = q11EdgeS001G038082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P02LogY ^ 2) 0 q11EdgeS001G038082P02LogP0 q11EdgeS001G038082P02LogP1 q11EdgeS001G038082P02LogP0_exact hBridge19
theorem q11EdgeS001G038082P02LogP2_exact : (q11EdgeS001G038082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G038082P02LogP2 := by
  have hBridge1 : q11EdgeS001G038082P02LogP2 = N3.frac (7592218105932857290323336505951338335063521) (1201764811672556368836653950499252904917231750625) := rfl
  have hBridge2 : q11EdgeS001G038082P02LogP1 = N3.frac (2755397994107721870961) (1096250341697805980135025) := rfl
  have hBridge3 : q11EdgeS001G038082P02LogY = N3.frac (-52491885031) (1047019742745) := rfl
  have hInt4 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52491885031 : Int) * (-52491885031 : Int) * (1096250341697805980135025 : Int) = (2755397994107721870961 : Int) * 1047019742745 * 1047019742745 := rfl
  have hBridge8 : (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogY) = N3.frac (2755397994107721870961) (1096250341697805980135025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P02LogY ^ 2) = (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogY) := pow_two q11EdgeS001G038082P02LogY
  have hBridge10 : (q11EdgeS001G038082P02LogY ^ 2) = N3.frac (2755397994107721870961) (1096250341697805980135025) := hBridge9.trans hBridge8
  have hInt11 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1201764811672556368836653950499252904917231750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2755397994107721870961 : Int) * (2755397994107721870961 : Int) * (1201764811672556368836653950499252904917231750625 : Int) = (7592218105932857290323336505951338335063521 : Int) * 1096250341697805980135025 * 1096250341697805980135025 := rfl
  have hBridge15 : (q11EdgeS001G038082P02LogP1 * (q11EdgeS001G038082P02LogY ^ 2)) = N3.frac (7592218105932857290323336505951338335063521) (1201764811672556368836653950499252904917231750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1201764811672556368836653950499252904917231750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1201764811672556368836653950499252904917231750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7592218105932857290323336505951338335063521 : Int) * 1201764811672556368836653950499252904917231750625 = (7592218105932857290323336505951338335063521 : Int) * 1201764811672556368836653950499252904917231750625 := rfl
  have hBridge19 : (q11EdgeS001G038082P02LogP1 * (q11EdgeS001G038082P02LogY ^ 2)) = q11EdgeS001G038082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P02LogY ^ 2) 1 q11EdgeS001G038082P02LogP1 q11EdgeS001G038082P02LogP2 q11EdgeS001G038082P02LogP1_exact hBridge19
theorem q11EdgeS001G038082P02LogP3_exact : (q11EdgeS001G038082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G038082P02LogP3 := by
  have hBridge1 : q11EdgeS001G038082P02LogP3 = N3.frac (20919582539915722415560264101443525279110396302651839190900313681) (1317435085436439371979855596291192810811927745648460557243442954628140625) := rfl
  have hBridge2 : q11EdgeS001G038082P02LogP2 = N3.frac (7592218105932857290323336505951338335063521) (1201764811672556368836653950499252904917231750625) := rfl
  have hBridge3 : q11EdgeS001G038082P02LogY = N3.frac (-52491885031) (1047019742745) := rfl
  have hInt4 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52491885031 : Int) * (-52491885031 : Int) * (1096250341697805980135025 : Int) = (2755397994107721870961 : Int) * 1047019742745 * 1047019742745 := rfl
  have hBridge8 : (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogY) = N3.frac (2755397994107721870961) (1096250341697805980135025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P02LogY ^ 2) = (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogY) := pow_two q11EdgeS001G038082P02LogY
  have hBridge10 : (q11EdgeS001G038082P02LogY ^ 2) = N3.frac (2755397994107721870961) (1096250341697805980135025) := hBridge9.trans hBridge8
  have hInt11 : (1201764811672556368836653950499252904917231750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1317435085436439371979855596291192810811927745648460557243442954628140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7592218105932857290323336505951338335063521 : Int) * (2755397994107721870961 : Int) * (1317435085436439371979855596291192810811927745648460557243442954628140625 : Int) = (20919582539915722415560264101443525279110396302651839190900313681 : Int) * 1201764811672556368836653950499252904917231750625 * 1096250341697805980135025 := rfl
  have hBridge15 : (q11EdgeS001G038082P02LogP2 * (q11EdgeS001G038082P02LogY ^ 2)) = N3.frac (20919582539915722415560264101443525279110396302651839190900313681) (1317435085436439371979855596291192810811927745648460557243442954628140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1317435085436439371979855596291192810811927745648460557243442954628140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1317435085436439371979855596291192810811927745648460557243442954628140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20919582539915722415560264101443525279110396302651839190900313681 : Int) * 1317435085436439371979855596291192810811927745648460557243442954628140625 = (20919582539915722415560264101443525279110396302651839190900313681 : Int) * 1317435085436439371979855596291192810811927745648460557243442954628140625 := rfl
  have hBridge19 : (q11EdgeS001G038082P02LogP2 * (q11EdgeS001G038082P02LogY ^ 2)) = q11EdgeS001G038082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P02LogY ^ 2) 2 q11EdgeS001G038082P02LogP2 q11EdgeS001G038082P02LogP3 q11EdgeS001G038082P02LogP2_exact hBridge19
theorem q11EdgeS001G038082P02LogP4_exact : (q11EdgeS001G038082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G038082P02LogP4 := by
  have hBridge1 : q11EdgeS001G038082P02LogP4 = N3.frac (57641775768054703043818376173091780046403856120817166206405140294029642149759104917441) (1444238662574374876415987518651021354979364444641276297524469657519936884622384214354602187890625) := rfl
  have hBridge2 : q11EdgeS001G038082P02LogP3 = N3.frac (20919582539915722415560264101443525279110396302651839190900313681) (1317435085436439371979855596291192810811927745648460557243442954628140625) := rfl
  have hBridge3 : q11EdgeS001G038082P02LogY = N3.frac (-52491885031) (1047019742745) := rfl
  have hInt4 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52491885031 : Int) * (-52491885031 : Int) * (1096250341697805980135025 : Int) = (2755397994107721870961 : Int) * 1047019742745 * 1047019742745 := rfl
  have hBridge8 : (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogY) = N3.frac (2755397994107721870961) (1096250341697805980135025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P02LogY ^ 2) = (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogY) := pow_two q11EdgeS001G038082P02LogY
  have hBridge10 : (q11EdgeS001G038082P02LogY ^ 2) = N3.frac (2755397994107721870961) (1096250341697805980135025) := hBridge9.trans hBridge8
  have hInt11 : (1317435085436439371979855596291192810811927745648460557243442954628140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1444238662574374876415987518651021354979364444641276297524469657519936884622384214354602187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20919582539915722415560264101443525279110396302651839190900313681 : Int) * (2755397994107721870961 : Int) * (1444238662574374876415987518651021354979364444641276297524469657519936884622384214354602187890625 : Int) = (57641775768054703043818376173091780046403856120817166206405140294029642149759104917441 : Int) * 1317435085436439371979855596291192810811927745648460557243442954628140625 * 1096250341697805980135025 := rfl
  have hBridge15 : (q11EdgeS001G038082P02LogP3 * (q11EdgeS001G038082P02LogY ^ 2)) = N3.frac (57641775768054703043818376173091780046403856120817166206405140294029642149759104917441) (1444238662574374876415987518651021354979364444641276297524469657519936884622384214354602187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1444238662574374876415987518651021354979364444641276297524469657519936884622384214354602187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1444238662574374876415987518651021354979364444641276297524469657519936884622384214354602187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57641775768054703043818376173091780046403856120817166206405140294029642149759104917441 : Int) * 1444238662574374876415987518651021354979364444641276297524469657519936884622384214354602187890625 = (57641775768054703043818376173091780046403856120817166206405140294029642149759104917441 : Int) * 1444238662574374876415987518651021354979364444641276297524469657519936884622384214354602187890625 := rfl
  have hBridge19 : (q11EdgeS001G038082P02LogP3 * (q11EdgeS001G038082P02LogY ^ 2)) = q11EdgeS001G038082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P02LogY ^ 2) 3 q11EdgeS001G038082P02LogP3 q11EdgeS001G038082P02LogP4 q11EdgeS001G038082P02LogP3_exact hBridge19
theorem q11EdgeS001G038082P02LogP5_exact : (q11EdgeS001G038082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G038082P02LogP5 := by
  have hBridge1 : q11EdgeS001G038082P02LogP5 = N3.frac (158826033328105017980452133194949864564588761799732752187032790321417910570424647983117823950505439960330801) (1583247127340340771619468484111868046202523269719432208362567557282906479484971794037948967874824402727516871357431640625) := rfl
  have hBridge2 : q11EdgeS001G038082P02LogP4 = N3.frac (57641775768054703043818376173091780046403856120817166206405140294029642149759104917441) (1444238662574374876415987518651021354979364444641276297524469657519936884622384214354602187890625) := rfl
  have hBridge3 : q11EdgeS001G038082P02LogY = N3.frac (-52491885031) (1047019742745) := rfl
  have hInt4 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52491885031 : Int) * (-52491885031 : Int) * (1096250341697805980135025 : Int) = (2755397994107721870961 : Int) * 1047019742745 * 1047019742745 := rfl
  have hBridge8 : (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogY) = N3.frac (2755397994107721870961) (1096250341697805980135025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P02LogY ^ 2) = (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogY) := pow_two q11EdgeS001G038082P02LogY
  have hBridge10 : (q11EdgeS001G038082P02LogY ^ 2) = N3.frac (2755397994107721870961) (1096250341697805980135025) := hBridge9.trans hBridge8
  have hInt11 : (1444238662574374876415987518651021354979364444641276297524469657519936884622384214354602187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1583247127340340771619468484111868046202523269719432208362567557282906479484971794037948967874824402727516871357431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57641775768054703043818376173091780046403856120817166206405140294029642149759104917441 : Int) * (2755397994107721870961 : Int) * (1583247127340340771619468484111868046202523269719432208362567557282906479484971794037948967874824402727516871357431640625 : Int) = (158826033328105017980452133194949864564588761799732752187032790321417910570424647983117823950505439960330801 : Int) * 1444238662574374876415987518651021354979364444641276297524469657519936884622384214354602187890625 * 1096250341697805980135025 := rfl
  have hBridge15 : (q11EdgeS001G038082P02LogP4 * (q11EdgeS001G038082P02LogY ^ 2)) = N3.frac (158826033328105017980452133194949864564588761799732752187032790321417910570424647983117823950505439960330801) (1583247127340340771619468484111868046202523269719432208362567557282906479484971794037948967874824402727516871357431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1583247127340340771619468484111868046202523269719432208362567557282906479484971794037948967874824402727516871357431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1583247127340340771619468484111868046202523269719432208362567557282906479484971794037948967874824402727516871357431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (158826033328105017980452133194949864564588761799732752187032790321417910570424647983117823950505439960330801 : Int) * 1583247127340340771619468484111868046202523269719432208362567557282906479484971794037948967874824402727516871357431640625 = (158826033328105017980452133194949864564588761799732752187032790321417910570424647983117823950505439960330801 : Int) * 1583247127340340771619468484111868046202523269719432208362567557282906479484971794037948967874824402727516871357431640625 := rfl
  have hBridge19 : (q11EdgeS001G038082P02LogP4 * (q11EdgeS001G038082P02LogY ^ 2)) = q11EdgeS001G038082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P02LogY ^ 2) 4 q11EdgeS001G038082P02LogP4 q11EdgeS001G038082P02LogP5 q11EdgeS001G038082P02LogP4_exact hBridge19
theorem q11EdgeS001G038082P02LogP6_exact : (q11EdgeS001G038082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G038082P02LogP6 := by
  have hBridge1 : q11EdgeS001G038082P02LogP6 = N3.frac (437628933644346747832089353139932517264303131665418512160870840919234462797899020657860519811879111690838390905948481504195769761) (1735635204338918307433734676989397333119235133168604544381716158000795245166670211176968408376841750013016119369325317281735184949373144775390625) := rfl
  have hBridge2 : q11EdgeS001G038082P02LogP5 = N3.frac (158826033328105017980452133194949864564588761799732752187032790321417910570424647983117823950505439960330801) (1583247127340340771619468484111868046202523269719432208362567557282906479484971794037948967874824402727516871357431640625) := rfl
  have hBridge3 : q11EdgeS001G038082P02LogY = N3.frac (-52491885031) (1047019742745) := rfl
  have hInt4 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52491885031 : Int) * (-52491885031 : Int) * (1096250341697805980135025 : Int) = (2755397994107721870961 : Int) * 1047019742745 * 1047019742745 := rfl
  have hBridge8 : (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogY) = N3.frac (2755397994107721870961) (1096250341697805980135025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P02LogY ^ 2) = (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogY) := pow_two q11EdgeS001G038082P02LogY
  have hBridge10 : (q11EdgeS001G038082P02LogY ^ 2) = N3.frac (2755397994107721870961) (1096250341697805980135025) := hBridge9.trans hBridge8
  have hInt11 : (1583247127340340771619468484111868046202523269719432208362567557282906479484971794037948967874824402727516871357431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1735635204338918307433734676989397333119235133168604544381716158000795245166670211176968408376841750013016119369325317281735184949373144775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (158826033328105017980452133194949864564588761799732752187032790321417910570424647983117823950505439960330801 : Int) * (2755397994107721870961 : Int) * (1735635204338918307433734676989397333119235133168604544381716158000795245166670211176968408376841750013016119369325317281735184949373144775390625 : Int) = (437628933644346747832089353139932517264303131665418512160870840919234462797899020657860519811879111690838390905948481504195769761 : Int) * 1583247127340340771619468484111868046202523269719432208362567557282906479484971794037948967874824402727516871357431640625 * 1096250341697805980135025 := rfl
  have hBridge15 : (q11EdgeS001G038082P02LogP5 * (q11EdgeS001G038082P02LogY ^ 2)) = N3.frac (437628933644346747832089353139932517264303131665418512160870840919234462797899020657860519811879111690838390905948481504195769761) (1735635204338918307433734676989397333119235133168604544381716158000795245166670211176968408376841750013016119369325317281735184949373144775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1735635204338918307433734676989397333119235133168604544381716158000795245166670211176968408376841750013016119369325317281735184949373144775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1735635204338918307433734676989397333119235133168604544381716158000795245166670211176968408376841750013016119369325317281735184949373144775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (437628933644346747832089353139932517264303131665418512160870840919234462797899020657860519811879111690838390905948481504195769761 : Int) * 1735635204338918307433734676989397333119235133168604544381716158000795245166670211176968408376841750013016119369325317281735184949373144775390625 = (437628933644346747832089353139932517264303131665418512160870840919234462797899020657860519811879111690838390905948481504195769761 : Int) * 1735635204338918307433734676989397333119235133168604544381716158000795245166670211176968408376841750013016119369325317281735184949373144775390625 := rfl
  have hBridge19 : (q11EdgeS001G038082P02LogP5 * (q11EdgeS001G038082P02LogY ^ 2)) = q11EdgeS001G038082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P02LogY ^ 2) 5 q11EdgeS001G038082P02LogP5 q11EdgeS001G038082P02LogP6 q11EdgeS001G038082P02LogP5_exact hBridge19
def q11EdgeS001G038082P02LogPositive : QI := ⟨((176738396997 : Rat) / 137438953472), ((706953587989 : Rat) / 549755813888)⟩
theorem q11EdgeS001G038082P02LogPositive_exact : logPos q11EdgeS001G038082P02LogArgument q11EdgeS001G038082P02LogK = q11EdgeS001G038082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G038082P02LogArgument q11EdgeS001G038082P02LogK q11EdgeS001G038082P02LogDown q11EdgeS001G038082P02LogUp q11EdgeS001G038082P02LogY q11EdgeS001G038082P02LogH0 q11EdgeS001G038082P02LogP6 q11EdgeS001G038082P02LogPositive
    q11EdgeS001G038082P02LogDown_exact q11EdgeS001G038082P02LogUp_exact q11EdgeS001G038082P02LogY_exact q11EdgeS001G038082P02LogH0_exact q11EdgeS001G038082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P02LogDown = N3.frac (497263928857) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G038082P02LogUp = N3.frac (994527857715) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G038082P02LogY = N3.frac (-52491885031) (1047019742745) := rfl
  have hBridge7 : q11EdgeS001G038082P02LogH0 = N3.frac (40670774131022672476992836813085597426033159959324597421967612063153304888014155023029162005101157918014057019673872966644) (40636676268402079804899691092204613185864763922798760014639233970261266306780942713640690175453826336672933031507412109375) := rfl
  have hBridge8 : q11EdgeS001G038082P02LogP6 = N3.frac (437628933644346747832089353139932517264303131665418512160870840919234462797899020657860519811879111690838390905948481504195769761) (1735635204338918307433734676989397333119235133168604544381716158000795245166670211176968408376841750013016119369325317281735184949373144775390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (497263928857 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 497263928856 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G038082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1047019742745 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1047019742744 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-52491885031 : Int) * 1 < (0 : Int) * 1047019742745 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52491885030 rfl
  have hBridge16 : q11EdgeS001G038082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G038082P02LogY) = N3.frac (52491885031) (1047019742745) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-52491885031) (1047019742745))
  have hInt18 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40636676268402079804899691092204613185864763922798760014639233970261266306780942713640690175453826336672933031507412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42547402332554192169549034357890042172766359992808914750932563185526816028963718889104657629867914164649200101853503606318510302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-52491885031 : Int) * (40670774131022672476992836813085597426033159959324597421967612063153304888014155023029162005101157918014057019673872966644 : Int) * (42547402332554192169549034357890042172766359992808914750932563185526816028963718889104657629867914164649200101853503606318510302734375 : Int) = (-2134885599807411054116675982603033616449282158978499404284282886224651991509329355369457929332043416957369204918599444879575745905964 : Int) * 1047019742745 * 40636676268402079804899691092204613185864763922798760014639233970261266306780942713640690175453826336672933031507412109375 := rfl
  have hBridge22 : (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogH0) = N3.frac (-2134885599807411054116675982603033616449282158978499404284282886224651991509329355369457929332043416957369204918599444879575745905964) (42547402332554192169549034357890042172766359992808914750932563185526816028963718889104657629867914164649200101853503606318510302734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42547402332554192169549034357890042172766359992808914750932563185526816028963718889104657629867914164649200101853503606318510302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42547402332554192169549034357890042172766359992808914750932563185526816028963718889104657629867914164649200101853503606318510302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2134885599807411054116675982603033616449282158978499404284282886224651991509329355369457929332043416957369204918599444879575745905964 : Int) * (42547402332554192169549034357890042172766359992808914750932563185526816028963718889104657629867914164649200101853503606318510302734375 : Int) = (-4269771199614822108233351965206067232898564317956998808568565772449303983018658710738915858664086833914738409837198889759151491811928 : Int) * 1 * 42547402332554192169549034357890042172766359992808914750932563185526816028963718889104657629867914164649200101853503606318510302734375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogH0)) = N3.frac (-4269771199614822108233351965206067232898564317956998808568565772449303983018658710738915858664086833914738409837198889759151491811928) (42547402332554192169549034357890042172766359992808914750932563185526816028963718889104657629867914164649200101853503606318510302734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1735635204338918307433734676989397333119235133168604544381716158000795245166670211176968408376841750013016119369325317281735184949373144775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1817244325146099754040839702636024466815090637541358146769182386831602411099826249154764286607712952114203737703609205344537876032907665891741132994384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52491885031 : Int) * (437628933644346747832089353139932517264303131665418512160870840919234462797899020657860519811879111690838390905948481504195769761 : Int) * (1817244325146099754040839702636024466815090637541358146769182386831602411099826249154764286607712952114203737703609205344537876032907665891741132994384765625 : Int) = (22971967671098177330300782817540496551336222627714404098847507558372745777720361980719908392399056078945896831436083625127274290410958347591 : Int) * 1047019742745 * 1735635204338918307433734676989397333119235133168604544381716158000795245166670211176968408376841750013016119369325317281735184949373144775390625 := rfl
  have hBridge32 : ((-q11EdgeS001G038082P02LogY) * q11EdgeS001G038082P02LogP6) = N3.frac (22971967671098177330300782817540496551336222627714404098847507558372745777720361980719908392399056078945896831436083625127274290410958347591) (1817244325146099754040839702636024466815090637541358146769182386831602411099826249154764286607712952114203737703609205344537876032907665891741132994384765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1047019742745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-52491885031 : Int) * (-52491885031 : Int) * (1096250341697805980135025 : Int) = (2755397994107721870961 : Int) * 1047019742745 * 1047019742745 := rfl
  have hBridge37 : (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogY) = N3.frac (2755397994107721870961) (1096250341697805980135025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G038082P02LogY ^ 2) = (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogY) := pow_two q11EdgeS001G038082P02LogY
  have hBridge39 : (q11EdgeS001G038082P02LogY ^ 2) = N3.frac (2755397994107721870961) (1096250341697805980135025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1096250341697805980135025 - (2755397994107721870961 : Int) * 1) * (1096250341697805980135025 : Int) = (1093494943703698258264064 : Int) * 1 * 1096250341697805980135025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G038082P02LogY ^ 2)) = N3.frac (1093494943703698258264064) (1096250341697805980135025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1817244325146099754040839702636024466815090637541358146769182386831602411099826249154764286607712952114203737703609205344537876032907665891741132994384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1096250341697805980135025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1812676726689932973737564673924876607412957704436032336742055751934196856070788665685742360701708368138660855603993479185060258363337735230665523200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1093494943703698258264064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (22971967671098177330300782817540496551336222627714404098847507558372745777720361980719908392399056078945896831436083625127274290410958347591 : Int) * 1096250341697805980135025 * (1812676726689932973737564673924876607412957704436032336742055751934196856070788665685742360701708368138660855603993479185060258363337735230665523200000000000 : Int) = (22971967671098177330300782817540496551336222627714404098847507558372745777720361980719908392399056078945896831436083625127274290410958347591 : Int) * 1817244325146099754040839702636024466815090637541358146769182386831602411099826249154764286607712952114203737703609205344537876032907665891741132994384765625 * (1093494943703698258264064 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G038082P02LogY) * q11EdgeS001G038082P02LogP6) / ((1 : Rat) - (q11EdgeS001G038082P02LogY ^ 2))) = N3.frac (22971967671098177330300782817540496551336222627714404098847507558372745777720361980719908392399056078945896831436083625127274290410958347591) (1812676726689932973737564673924876607412957704436032336742055751934196856070788665685742360701708368138660855603993479185060258363337735230665523200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1812676726689932973737564673924876607412957704436032336742055751934196856070788665685742360701708368138660855603993479185060258363337735230665523200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (906338363344966486868782336962438303706478852218016168371027875967098428035394332842871180350854184069330427801996739592530129181668867615332761600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (22971967671098177330300782817540496551336222627714404098847507558372745777720361980719908392399056078945896831436083625127274290410958347591 : Int) * (906338363344966486868782336962438303706478852218016168371027875967098428035394332842871180350854184069330427801996739592530129181668867615332761600000000000 : Int) = (22971967671098177330300782817540496551336222627714404098847507558372745777720361980719908392399056078945896831436083625127274290410958347591 : Int) * 1 * 1812676726689932973737564673924876607412957704436032336742055751934196856070788665685742360701708368138660855603993479185060258363337735230665523200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G038082P02LogY) * q11EdgeS001G038082P02LogP6) / ((1 : Rat) - (q11EdgeS001G038082P02LogY ^ 2)))) = N3.frac (22971967671098177330300782817540496551336222627714404098847507558372745777720361980719908392399056078945896831436083625127274290410958347591) (906338363344966486868782336962438303706478852218016168371027875967098428035394332842871180350854184069330427801996739592530129181668867615332761600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G038082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G038082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G038082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G038082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((994527857715 : Int) * 549755813888 - (497263928857 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G038082P02LogUp - q11EdgeS001G038082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (994527857714 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (497263928857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (994527857714 : Int) = (1 : Int) * 1099511627776 * (497263928857 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G038082P02LogUp - q11EdgeS001G038082P02LogDown) / q11EdgeS001G038082P02LogDown) = N3.frac (1) (994527857714) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (42547402332554192169549034357890042172766359992808914750932563185526816028963718889104657629867914164649200101853503606318510302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (906338363344966486868782336962438303706478852218016168371027875967098428035394332842871180350854184069330427801996739592530129181668867615332761600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (13957610795512483897779247989221549877079774324157448992913829289893315791745072725780216177403154434667688588150749789724963989397700561276124528640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4269771199614822108233351965206067232898564317956998808568565772449303983018658710738915858664086833914738409837198889759151491811928 : Int) * 906338363344966486868782336962438303706478852218016168371027875967098428035394332842871180350854184069330427801996739592530129181668867615332761600000000000 - (22971967671098177330300782817540496551336222627714404098847507558372745777720361980719908392399056078945896831436083625127274290410958347591 : Int) * 42547402332554192169549034357890042172766359992808914750932563185526816028963718889104657629867914164649200101853503606318510302734375) * (13957610795512483897779247989221549877079774324157448992913829289893315791745072725780216177403154434667688588150749789724963989397700561276124528640000000000 : Int) = (-1400691965265144977634136881459150514441305777066046058876481389649115553346869558880679679283681032569099403089558197109561719129352289075509945355333239519 : Int) * 42547402332554192169549034357890042172766359992808914750932563185526816028963718889104657629867914164649200101853503606318510302734375 * 906338363344966486868782336962438303706478852218016168371027875967098428035394332842871180350854184069330427801996739592530129181668867615332761600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082P02LogY) * q11EdgeS001G038082P02LogP6) / ((1 : Rat) - (q11EdgeS001G038082P02LogY ^ 2))))) = N3.frac (-1400691965265144977634136881459150514441305777066046058876481389649115553346869558880679679283681032569099403089558197109561719129352289075509945355333239519) (13957610795512483897779247989221549877079774324157448992913829289893315791745072725780216177403154434667688588150749789724963989397700561276124528640000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G038082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13957610795512483897779247989221549877079774324157448992913829289893315791745072725780216177403154434667688588150749789724963989397700561276124528640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (681523964624633002821252343223708490091785855671750439107120570795572060143802379188487118037263400130258231843298329576414257294809597718560768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1400691965265144977634136881459150514441305777066046058876481389649115553346869558880679679283681032569099403089558197109561719129352289075509945355333239519 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 13957610795512483897779247989221549877079774324157448992913829289893315791745072725780216177403154434667688588150749789724963989397700561276124528640000000000) * (681523964624633002821252343223708490091785855671750439107120570795572060143802379188487118037263400130258231843298329576414257294809597718560768000000000000000000000 : Int) = (876399666760738386263605749682445668925075697869028434211591298303606030016773414185343494661885394863575308000188391713177966419529545543719345110356712207465632637 : Int) * 13957610795512483897779247989221549877079774324157448992913829289893315791745072725780216177403154434667688588150749789724963989397700561276124528640000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082P02LogY) * q11EdgeS001G038082P02LogP6) / ((1 : Rat) - (q11EdgeS001G038082P02LogY ^ 2))))) + ((q11EdgeS001G038082P02LogK : Rat) * L2.lo)) = N3.frac (876399666760738386263605749682445668925075697869028434211591298303606030016773414185343494661885394863575308000188391713177966419529545543719345110356712207465632637) (681523964624633002821252343223708490091785855671750439107120570795572060143802379188487118037263400130258231843298329576414257294809597718560768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (42547402332554192169549034357890042172766359992808914750932563185526816028963718889104657629867914164649200101853503606318510302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (906338363344966486868782336962438303706478852218016168371027875967098428035394332842871180350854184069330427801996739592530129181668867615332761600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (69788053977562419488896239946107749385398871620787244964569146449466578958725363628901080887015772173338442940753748948624819946988502806380622643200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4269771199614822108233351965206067232898564317956998808568565772449303983018658710738915858664086833914738409837198889759151491811928 : Int) * 906338363344966486868782336962438303706478852218016168371027875967098428035394332842871180350854184069330427801996739592530129181668867615332761600000000000 + (22971967671098177330300782817540496551336222627714404098847507558372745777720361980719908392399056078945896831436083625127274290410958347591 : Int) * 42547402332554192169549034357890042172766359992808914750932563185526816028963718889104657629867914164649200101853503606318510302734375) * (69788053977562419488896239946107749385398871620787244964569146449466578958725363628901080887015772173338442940753748948624819946988502806380622643200000000000 : Int) = (-7003459826325721350487663058176443705885974984093761388604122280227346544218183805000548627482660131979604585993154827879696554489883175777309003489080668581 : Int) * 42547402332554192169549034357890042172766359992808914750932563185526816028963718889104657629867914164649200101853503606318510302734375 * 906338363344966486868782336962438303706478852218016168371027875967098428035394332842871180350854184069330427801996739592530129181668867615332761600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082P02LogY) * q11EdgeS001G038082P02LogP6) / ((1 : Rat) - (q11EdgeS001G038082P02LogY ^ 2))))) = N3.frac (-7003459826325721350487663058176443705885974984093761388604122280227346544218183805000548627482660131979604585993154827879696554489883175777309003489080668581) (69788053977562419488896239946107749385398871620787244964569146449466578958725363628901080887015772173338442940753748948624819946988502806380622643200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (69788053977562419488896239946107749385398871620787244964569146449466578958725363628901080887015772173338442940753748948624819946988502806380622643200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (994527857714 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (69788053977562419488896239946107749385398871620787244964569146449466578958725363628901080887015772173338442940753748948624819946988502806380622643200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7003459826325721350487663058176443705885974984093761388604122280227346544218183805000548627482660131979604585993154827879696554489883175777309003489080668581 : Int) * 994527857714 + (1 : Int) * 69788053977562419488896239946107749385398871620787244964569146449466578958725363628901080887015772173338442940753748948624819946988502806380622643200000000000) * (69788053977562419488896239946107749385398871620787244964569146449466578958725363628901080887015772173338442940753748948624819946988502806380622643200000000000 : Int) = (-7003459826255549305093202499514333348265936037266461946165180679958863723974999962936392047105351221166845713364583893959688618372575248464790654689080668581 : Int) * 69788053977562419488896239946107749385398871620787244964569146449466578958725363628901080887015772173338442940753748948624819946988502806380622643200000000000 * 994527857714 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082P02LogY) * q11EdgeS001G038082P02LogP6) / ((1 : Rat) - (q11EdgeS001G038082P02LogY ^ 2))))) + ((q11EdgeS001G038082P02LogUp - q11EdgeS001G038082P02LogDown) / q11EdgeS001G038082P02LogDown)) = N3.frac (-7003459826255549305093202499514333348265936037266461946165180679958863723974999962936392047105351221166845713364583893959688618372575248464790654689080668581) (69788053977562419488896239946107749385398871620787244964569146449466578958725363628901080887015772173338442940753748948624819946988502806380622643200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G038082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (69788053977562419488896239946107749385398871620787244964569146449466578958725363628901080887015772173338442940753748948624819946988502806380622643200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (681523964624633002821252343223708490091785855671750439107120570795572060143802379188487118037263400130258231843298329576414257294809597718560768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7003459826255549305093202499514333348265936037266461946165180679958863723974999962936392047105351221166845713364583893959688618372575248464790654689080668581 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 69788053977562419488896239946107749385398871620787244964569146449466578958725363628901080887015772173338442940753748948624819946988502806380622643200000000000) * (681523964624633002821252343223708490091785855671750439107120570795572060143802379188487118037263400130258231843298329576414257294809597718560768000000000000000000000 : Int) = (876399666761423694693459831867372857039513054587348588967333720291186972718809411493604622662183292021157861358169237767228717036284366782098336438301658834680097923 : Int) * 69788053977562419488896239946107749385398871620787244964569146449466578958725363628901080887015772173338442940753748948624819946988502806380622643200000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082P02LogY) * q11EdgeS001G038082P02LogP6) / ((1 : Rat) - (q11EdgeS001G038082P02LogY ^ 2))))) + ((q11EdgeS001G038082P02LogUp - q11EdgeS001G038082P02LogDown) / q11EdgeS001G038082P02LogDown)) + ((q11EdgeS001G038082P02LogK : Rat) * L2.hi)) = N3.frac (876399666761423694693459831867372857039513054587348588967333720291186972718809411493604622662183292021157861358169237767228717036284366782098336438301658834680097923) (681523964624633002821252343223708490091785855671750439107120570795572060143802379188487118037263400130258231843298329576414257294809597718560768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (681523964624633002821252343223708490091785855671750439107120570795572060143802379188487118037263400130258231843298329576414257294809597718560768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1413907175976 : Int) * 681523964624633002821252343223708490091785855671750439107120570795572060143802379188487118037263400130258231843298329576414257294809597718560768000000000000000000000 ≤ (876399666760738386263605749682445668925075697869028434211591298303606030016773414185343494661885394863575308000188391713177966419529545543719345110356712207465632637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61250303978855137352281296959244520609242357028478398530582351019606797264339101459911238173069217262675754549816339906701544029516193563305427238107960285501325312 rfl
  have hInt115 : (876399666760738386263605749682445668925075697869028434211591298303606030016773414185343494661885394863575308000188391713177966419529545543719345110356712207465632637 : Int) * 1099511627776 < ((1413907175976 : Int)+1) * 681523964624633002821252343223708490091785855671750439107120570795572060143802379188487118037263400130258231843298329576414257294809597718560768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 620273660645777865468971046264463969482543498643272040576538219775965262879463277728575879864194182867582477293481989669712713265293404155255340761892039714498674687 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082P02LogY) * q11EdgeS001G038082P02LogP6) / ((1 : Rat) - (q11EdgeS001G038082P02LogY ^ 2))))) + ((q11EdgeS001G038082P02LogK : Rat) * L2.lo))) = N3.frac (1413907175976) 1099511627776 := root129_rdn_cert (1413907175976 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (681523964624633002821252343223708490091785855671750439107120570795572060143802379188487118037263400130258231843298329576414257294809597718560768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1413907175978 : Int)-1) * 681523964624633002821252343223708490091785855671750439107120570795572060143802379188487118037263400130258231843298329576414257294809597718560768000000000000000000000 < (876399666761423694693459831867372857039513054587348588967333720291186972718809411493604622662183292021157861358169237767228717036284366782098336438301658834680097923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133230926591698751838804209479114282260419377151306042365277347096221886874284021944856836779242640864312408225525299473016725240687474434480762240125747548806709247 rfl
  have hInt119 : (876399666761423694693459831867372857039513054587348588967333720291186972718809411493604622662183292021157861358169237767228717036284366782098336438301658834680097923 : Int) * 1099511627776 ≤ (1413907175978 : Int) * 681523964624633002821252343223708490091785855671750439107120570795572060143802379188487118037263400130258231843298329576414257294809597718560768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 548293038032934250982448133744594207831366478520444396741843223699350173269518357243630281258020759265945823617773030103397532054122123284080005759874252451193290752 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082P02LogY) * q11EdgeS001G038082P02LogP6) / ((1 : Rat) - (q11EdgeS001G038082P02LogY ^ 2))))) + ((q11EdgeS001G038082P02LogUp - q11EdgeS001G038082P02LogDown) / q11EdgeS001G038082P02LogDown)) + ((q11EdgeS001G038082P02LogK : Rat) * L2.hi))) = N3.frac (1413907175978) 1099511627776 := root129_rup_cert (1413907175978 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G038082P02LogPositive.lo = N3.frac (176738396997) (137438953472) := rfl
  have hBridge122 : q11EdgeS001G038082P02LogPositive.hi = N3.frac (706953587989) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1413907175976 : Int) * 137438953472 = (176738396997 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082P02LogY) * q11EdgeS001G038082P02LogP6) / ((1 : Rat) - (q11EdgeS001G038082P02LogY ^ 2))))) + ((q11EdgeS001G038082P02LogK : Rat) * L2.lo))) = q11EdgeS001G038082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1413907175978 : Int) * 549755813888 = (706953587989 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G038082P02LogY * q11EdgeS001G038082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082P02LogY) * q11EdgeS001G038082P02LogP6) / ((1 : Rat) - (q11EdgeS001G038082P02LogY ^ 2))))) + ((q11EdgeS001G038082P02LogUp - q11EdgeS001G038082P02LogDown) / q11EdgeS001G038082P02LogDown)) + ((q11EdgeS001G038082P02LogK : Rat) * L2.hi))) = q11EdgeS001G038082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G038082P02LogValue : QI := ⟨((176738396997 : Rat) / 137438953472), ((706953587989 : Rat) / 549755813888)⟩
theorem q11EdgeS001G038082P02LogValue_exact : logI q11EdgeS001G038082P02LogArgument = q11EdgeS001G038082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G038082P02LogArgument q11EdgeS001G038082P02LogK q11EdgeS001G038082P02LogPositive q11EdgeS001G038082P02LogValue q11EdgeS001G038082P02LogK_exact q11EdgeS001G038082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P02LogArgument = N3.frac (5694397284488524730014191188009809067455481) (1573876482921484851173882678244162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1573876482921484851173882678244162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1573876482921484851173882678244162024999999 rfl
  have hInt7 : (0 : Int) * 1573876482921484851173882678244162025000000 < (5694397284488524730014191188009809067455481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5694397284488524730014191188009809067455480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G038082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082P02LogPositive.lo = N3.frac (176738396997) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G038082P02LogPositive.hi = N3.frac (706953587989) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G038082P02LogValue.lo = N3.frac (176738396997) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G038082P02LogValue.hi = N3.frac (706953587989) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (176738396997 : Int) * 137438953472 = (176738396997 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G038082P02LogPositive.lo = q11EdgeS001G038082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (706953587989 : Int) * 549755813888 = (706953587989 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G038082P02LogPositive.hi = q11EdgeS001G038082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G038082P02AtanMagnitude : Rat := ((2380046570514168885941 : Rat) / 172556097175000000000)
def q11EdgeS001G038082P02AtanReduced : Rat := ((172556097175000000000 : Rat) / 2380046570514168885941)
def q11EdgeS001G038082P02AtanRatio : Rat := ((172556097175000000000 : Rat) / 2380046570514168885941)
def q11EdgeS001G038082P02AtanDown : Rat := ((79715849949 : Rat) / 1099511627776)
def q11EdgeS001G038082P02AtanUp : Rat := ((39857924975 : Rat) / 549755813888)
def q11EdgeS001G038082P02AtanIndex : Nat := 0
theorem q11EdgeS001G038082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G038082P02AtanArgument = q11EdgeS001G038082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G038082P02AtanArgument = N3.frac (2380046570514168885941) (172556097175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt5 : (0 : Int) * 172556097175000000000 ≤ (2380046570514168885941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2380046570514168885941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G038082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G038082P02AtanMagnitude = N3.frac (2380046570514168885941) (172556097175000000000) := rfl
  have hInt8 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2380046570514168885941 : Int) * 172556097175000000000 = (2380046570514168885941 : Int) * 172556097175000000000 := rfl
  have hBridge11 : q11EdgeS001G038082P02AtanArgument = q11EdgeS001G038082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G038082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G038082P02AtanMagnitude = q11EdgeS001G038082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G038082P02AtanMagnitude = N3.frac (2380046570514168885941) (172556097175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt5 : (1 : Int) * 172556097175000000000 < (2380046570514168885941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2207490473339168885940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G038082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2380046570514168885941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2380046570514168885941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 172556097175000000000 * (2380046570514168885941 : Int) = (172556097175000000000 : Int) * 1 * (2380046570514168885941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G038082P02AtanMagnitude) = N3.frac (172556097175000000000) (2380046570514168885941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G038082P02AtanReduced = N3.frac (172556097175000000000) (2380046570514168885941) := rfl
  have hInt14 : (2380046570514168885941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2380046570514168885941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (172556097175000000000 : Int) * 2380046570514168885941 = (172556097175000000000 : Int) * 2380046570514168885941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G038082P02AtanMagnitude) = q11EdgeS001G038082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G038082P02AtanIndex_exact : atIdx q11EdgeS001G038082P02AtanReduced = q11EdgeS001G038082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G038082P02AtanReduced = N3.frac (172556097175000000000) (2380046570514168885941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2380046570514168885941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2380046570514168885940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (172556097175000000000 : Int) * 8 < (1 : Int) * 2380046570514168885941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 999597793114168885940 rfl
  have hBridge13 : q11EdgeS001G038082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G038082P02AtanIndex]
theorem q11EdgeS001G038082P02AtanRatio_exact : (q11EdgeS001G038082P02AtanReduced - (q11EdgeS001G038082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G038082P02AtanReduced * ((q11EdgeS001G038082P02AtanIndex : Rat) / 4)) = q11EdgeS001G038082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G038082P02AtanReduced = N3.frac (172556097175000000000) (2380046570514168885941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G038082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G038082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G038082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G038082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2380046570514168885941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2380046570514168885941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((172556097175000000000 : Int) * 1 - (0 : Int) * 2380046570514168885941) * (2380046570514168885941 : Int) = (172556097175000000000 : Int) * 2380046570514168885941 * 1 := rfl
  have hBridge16 : (q11EdgeS001G038082P02AtanReduced - ((q11EdgeS001G038082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (172556097175000000000) (2380046570514168885941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2380046570514168885941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (172556097175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2380046570514168885941 * 1 := rfl
  have hBridge22 : (q11EdgeS001G038082P02AtanReduced * ((q11EdgeS001G038082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G038082P02AtanReduced * ((q11EdgeS001G038082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2380046570514168885941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2380046570514168885941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (172556097175000000000 : Int) * 1 * (2380046570514168885941 : Int) = (172556097175000000000 : Int) * 2380046570514168885941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082P02AtanReduced - ((q11EdgeS001G038082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082P02AtanReduced * ((q11EdgeS001G038082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (172556097175000000000) (2380046570514168885941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G038082P02AtanRatio = N3.frac (172556097175000000000) (2380046570514168885941) := rfl
  have hInt35 : (2380046570514168885941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2380046570514168885941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (172556097175000000000 : Int) * 2380046570514168885941 = (172556097175000000000 : Int) * 2380046570514168885941 := rfl
  have hBridge38 : ((q11EdgeS001G038082P02AtanReduced - ((q11EdgeS001G038082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082P02AtanReduced * ((q11EdgeS001G038082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G038082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G038082P02AtanDown_exact : rdn q11EdgeS001G038082P02AtanRatio = q11EdgeS001G038082P02AtanDown := by
  have hBridge1 : q11EdgeS001G038082P02AtanRatio = N3.frac (172556097175000000000) (2380046570514168885941) := rfl
  have hInt2 : 0 < (2380046570514168885941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (79715849949 : Int) * 2380046570514168885941 ≤ (172556097175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 818350442682748332991 rfl
  have hInt4 : (172556097175000000000 : Int) * 1099511627776 < ((79715849949 : Int)+1) * 2380046570514168885941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1561696127831420552949 rfl
  have hBridge5 : (rdn q11EdgeS001G038082P02AtanRatio) = N3.frac (79715849949) 1099511627776 := root129_rdn_cert (79715849949 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082P02AtanDown = N3.frac (79715849949) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79715849949 : Int) * 1099511627776 = (79715849949 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G038082P02AtanRatio) = q11EdgeS001G038082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G038082P02AtanUp_exact : rup q11EdgeS001G038082P02AtanRatio = q11EdgeS001G038082P02AtanUp := by
  have hBridge1 : q11EdgeS001G038082P02AtanRatio = N3.frac (172556097175000000000) (2380046570514168885941) := rfl
  have hInt2 : 0 < (2380046570514168885941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((79715849950 : Int)-1) * 2380046570514168885941 < (172556097175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 818350442682748332990 rfl
  have hInt4 : (172556097175000000000 : Int) * 1099511627776 ≤ (79715849950 : Int) * 2380046570514168885941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1561696127831420552950 rfl
  have hBridge5 : (rup q11EdgeS001G038082P02AtanRatio) = N3.frac (79715849950) 1099511627776 := root129_rup_cert (79715849950 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082P02AtanUp = N3.frac (39857924975) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79715849950 : Int) * 549755813888 = (39857924975 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G038082P02AtanRatio) = q11EdgeS001G038082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G038082P02AtanH0 : Rat := ((992429759298039461457087170260167931430446736705465677485225387649800516847943532900961805830912710885530245820309594858917 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G038082P02AtanH1 : Rat := ((819771123116457086823572623658026794051180087844548035479131280169471620389640391478914118228037129 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G038082P02AtanH2 : Rat := ((135538502772731337958883656127572240016851881552304982231433325332091254677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G038082P02AtanH3 : Rat := ((16011074674420704802031535681400346004878312594615 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G038082P02AtanH4 : Rat := ((13240992465163097572044527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G038082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082P02AtanP1 : Rat := ((6354616733091483302601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G038082P02AtanP2 : Rat := ((40381153824486275940005203239720786133365201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G038082P02AtanP3 : Rat := ((256606755794621635531915375039386599540490758095096586425526187801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G038082P02AtanP4 : Rat := ((1630637584196822590044757079056924367343825289002143096925686982680223635322248837770401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G038082P02AtanP5 : Rat := ((10362076878145001307678454090043112526235412437323665048107070691933586196247193856534130169293503152844113001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G038082P02AtanP6 : Rat := ((65847027119440584324698550302346140270944753535746763438954161190749401337728098600812983565567037934613257924012431276451921215601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G038082P02AtanH6_exact : hsum (-q11EdgeS001G038082P02AtanDown ^ 2) 6 0 = q11EdgeS001G038082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G038082P02AtanDown = N3.frac (79715849949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79715849949 : Int) * (79715849949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6354616733091483302601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanDown) = N3.frac (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P02AtanDown ^ 2) = (q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanDown) := pow_two q11EdgeS001G038082P02AtanDown
  have hBridge8 : (q11EdgeS001G038082P02AtanDown ^ 2) = N3.frac (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P02AtanDown ^ 2)) = N3.frac (-6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G038082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G038082P02AtanH5_exact : hsum (-q11EdgeS001G038082P02AtanDown ^ 2) 5 1 = q11EdgeS001G038082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G038082P02AtanDown = N3.frac (79715849949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79715849949 : Int) * (79715849949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6354616733091483302601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanDown) = N3.frac (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P02AtanDown ^ 2) = (q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanDown) := pow_two q11EdgeS001G038082P02AtanDown
  have hBridge8 : (q11EdgeS001G038082P02AtanDown ^ 2) = N3.frac (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P02AtanDown ^ 2)) = N3.frac (-6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6354616733091483302601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P02AtanDown ^ 2)) * q11EdgeS001G038082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082P02AtanDown ^ 2)) * q11EdgeS001G038082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082P02AtanDown ^ 2)) * q11EdgeS001G038082P02AtanH6)) = q11EdgeS001G038082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P02AtanDown ^ 2) 5 0 q11EdgeS001G038082P02AtanH6 q11EdgeS001G038082P02AtanH5 q11EdgeS001G038082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_aec87ffba727e955 : q11EdgeS001G038082P02AtanH4 = N3.frac (13240992465163097572044527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G038082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P02AtanH4_exact : hsum (-q11EdgeS001G038082P02AtanDown ^ 2) 4 2 = q11EdgeS001G038082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G038082P02AtanDown = N3.frac (79715849949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79715849949 : Int) * (79715849949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6354616733091483302601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanDown) = N3.frac (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P02AtanDown ^ 2) = (q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanDown) := pow_two q11EdgeS001G038082P02AtanDown
  have hBridge8 : (q11EdgeS001G038082P02AtanDown ^ 2) = N3.frac (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P02AtanDown ^ 2)) = N3.frac (-6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P02AtanH4 = N3.frac (13240992465163097572044527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aec87ffba727e955
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6354616733091483302601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6354616733091483302601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P02AtanDown ^ 2)) * q11EdgeS001G038082P02AtanH5) = N3.frac (-6354616733091483302601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6354616733091483302601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13240992465163097572044527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082P02AtanDown ^ 2)) * q11EdgeS001G038082P02AtanH5)) = N3.frac (13240992465163097572044527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13240992465163097572044527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13240992465163097572044527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082P02AtanDown ^ 2)) * q11EdgeS001G038082P02AtanH5)) = q11EdgeS001G038082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P02AtanDown ^ 2) 4 1 q11EdgeS001G038082P02AtanH5 q11EdgeS001G038082P02AtanH4 q11EdgeS001G038082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2c89d64f0cc2f849 : q11EdgeS001G038082P02AtanH3 = N3.frac (16011074674420704802031535681400346004878312594615) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G038082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P02AtanH3_exact : hsum (-q11EdgeS001G038082P02AtanDown ^ 2) 3 3 = q11EdgeS001G038082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G038082P02AtanDown = N3.frac (79715849949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79715849949 : Int) * (79715849949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6354616733091483302601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanDown) = N3.frac (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P02AtanDown ^ 2) = (q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanDown) := pow_two q11EdgeS001G038082P02AtanDown
  have hBridge8 : (q11EdgeS001G038082P02AtanDown ^ 2) = N3.frac (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P02AtanDown ^ 2)) = N3.frac (-6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P02AtanH3 = N3.frac (16011074674420704802031535681400346004878312594615) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2c89d64f0cc2f849
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P02AtanH4 = N3.frac (13240992465163097572044527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aec87ffba727e955
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6354616733091483302601 : Int) * (13240992465163097572044527 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-9349048031318185458428211211252458762420768303 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P02AtanDown ^ 2)) * q11EdgeS001G038082P02AtanH4) = N3.frac (-9349048031318185458428211211252458762420768303) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-9349048031318185458428211211252458762420768303 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16011074674420704802031535681400346004878312594615 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082P02AtanDown ^ 2)) * q11EdgeS001G038082P02AtanH4)) = N3.frac (16011074674420704802031535681400346004878312594615) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16011074674420704802031535681400346004878312594615 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16011074674420704802031535681400346004878312594615 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082P02AtanDown ^ 2)) * q11EdgeS001G038082P02AtanH4)) = q11EdgeS001G038082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P02AtanDown ^ 2) 3 2 q11EdgeS001G038082P02AtanH4 q11EdgeS001G038082P02AtanH3 q11EdgeS001G038082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_24f6fd83c8d19a4f : q11EdgeS001G038082P02AtanH2 = N3.frac (135538502772731337958883656127572240016851881552304982231433325332091254677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G038082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P02AtanH2_exact : hsum (-q11EdgeS001G038082P02AtanDown ^ 2) 2 4 = q11EdgeS001G038082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G038082P02AtanDown = N3.frac (79715849949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79715849949 : Int) * (79715849949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6354616733091483302601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanDown) = N3.frac (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P02AtanDown ^ 2) = (q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanDown) := pow_two q11EdgeS001G038082P02AtanDown
  have hBridge8 : (q11EdgeS001G038082P02AtanDown ^ 2) = N3.frac (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P02AtanDown ^ 2)) = N3.frac (-6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P02AtanH2 = N3.frac (135538502772731337958883656127572240016851881552304982231433325332091254677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_24f6fd83c8d19a4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P02AtanH3 = N3.frac (16011074674420704802031535681400346004878312594615) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2c89d64f0cc2f849
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6354616733091483302601 : Int) * (16011074674420704802031535681400346004878312594615 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-101744243040851083806050285926497140372875701423535508786070433488093615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P02AtanDown ^ 2)) * q11EdgeS001G038082P02AtanH3) = N3.frac (-101744243040851083806050285926497140372875701423535508786070433488093615) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-101744243040851083806050285926497140372875701423535508786070433488093615 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135538502772731337958883656127572240016851881552304982231433325332091254677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082P02AtanDown ^ 2)) * q11EdgeS001G038082P02AtanH3)) = N3.frac (135538502772731337958883656127572240016851881552304982231433325332091254677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135538502772731337958883656127572240016851881552304982231433325332091254677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135538502772731337958883656127572240016851881552304982231433325332091254677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082P02AtanDown ^ 2)) * q11EdgeS001G038082P02AtanH3)) = q11EdgeS001G038082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P02AtanDown ^ 2) 2 3 q11EdgeS001G038082P02AtanH3 q11EdgeS001G038082P02AtanH2 q11EdgeS001G038082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c65ef99006ec3d9c : q11EdgeS001G038082P02AtanH1 = N3.frac (819771123116457086823572623658026794051180087844548035479131280169471620389640391478914118228037129) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G038082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P02AtanH1_exact : hsum (-q11EdgeS001G038082P02AtanDown ^ 2) 1 5 = q11EdgeS001G038082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G038082P02AtanDown = N3.frac (79715849949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79715849949 : Int) * (79715849949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6354616733091483302601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanDown) = N3.frac (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P02AtanDown ^ 2) = (q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanDown) := pow_two q11EdgeS001G038082P02AtanDown
  have hBridge8 : (q11EdgeS001G038082P02AtanDown ^ 2) = N3.frac (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P02AtanDown ^ 2)) = N3.frac (-6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P02AtanH1 = N3.frac (819771123116457086823572623658026794051180087844548035479131280169471620389640391478914118228037129) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c65ef99006ec3d9c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P02AtanH2 = N3.frac (135538502772731337958883656127572240016851881552304982231433325332091254677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_24f6fd83c8d19a4f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6354616733091483302601 : Int) * (135538502772731337958883656127572240016851881552304982231433325332091254677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-861295237697764966170244405750256690287051087587760316826579614027658011968740093308761747514877 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P02AtanDown ^ 2)) * q11EdgeS001G038082P02AtanH2) = N3.frac (-861295237697764966170244405750256690287051087587760316826579614027658011968740093308761747514877) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-861295237697764966170244405750256690287051087587760316826579614027658011968740093308761747514877 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819771123116457086823572623658026794051180087844548035479131280169471620389640391478914118228037129 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082P02AtanDown ^ 2)) * q11EdgeS001G038082P02AtanH2)) = N3.frac (819771123116457086823572623658026794051180087844548035479131280169471620389640391478914118228037129) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819771123116457086823572623658026794051180087844548035479131280169471620389640391478914118228037129 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819771123116457086823572623658026794051180087844548035479131280169471620389640391478914118228037129 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082P02AtanDown ^ 2)) * q11EdgeS001G038082P02AtanH2)) = q11EdgeS001G038082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P02AtanDown ^ 2) 1 4 q11EdgeS001G038082P02AtanH2 q11EdgeS001G038082P02AtanH1 q11EdgeS001G038082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4b21d435899aa335 : q11EdgeS001G038082P02AtanH0 = N3.frac (992429759298039461457087170260167931430446736705465677485225387649800516847943532900961805830912710885530245820309594858917) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G038082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P02AtanH0_exact : hsum (-q11EdgeS001G038082P02AtanDown ^ 2) 0 6 = q11EdgeS001G038082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G038082P02AtanDown = N3.frac (79715849949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79715849949 : Int) * (79715849949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6354616733091483302601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanDown) = N3.frac (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P02AtanDown ^ 2) = (q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanDown) := pow_two q11EdgeS001G038082P02AtanDown
  have hBridge8 : (q11EdgeS001G038082P02AtanDown ^ 2) = N3.frac (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P02AtanDown ^ 2)) = N3.frac (-6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P02AtanH0 = N3.frac (992429759298039461457087170260167931430446736705465677485225387649800516847943532900961805830912710885530245820309594858917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4b21d435899aa335
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P02AtanH1 = N3.frac (819771123116457086823572623658026794051180087844548035479131280169471620389640391478914118228037129) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c65ef99006ec3d9c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6354616733091483302601 : Int) * (819771123116457086823572623658026794051180087844548035479131280169471620389640391478914118228037129 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1736443765420345560441710960991640186489993533785374954578464618348817628540327031451655181940354217292475389198190090843 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P02AtanDown ^ 2)) * q11EdgeS001G038082P02AtanH1) = N3.frac (-1736443765420345560441710960991640186489993533785374954578464618348817628540327031451655181940354217292475389198190090843) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1736443765420345560441710960991640186489993533785374954578464618348817628540327031451655181940354217292475389198190090843 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992429759298039461457087170260167931430446736705465677485225387649800516847943532900961805830912710885530245820309594858917 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082P02AtanDown ^ 2)) * q11EdgeS001G038082P02AtanH1)) = N3.frac (992429759298039461457087170260167931430446736705465677485225387649800516847943532900961805830912710885530245820309594858917) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992429759298039461457087170260167931430446736705465677485225387649800516847943532900961805830912710885530245820309594858917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992429759298039461457087170260167931430446736705465677485225387649800516847943532900961805830912710885530245820309594858917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082P02AtanDown ^ 2)) * q11EdgeS001G038082P02AtanH1)) = q11EdgeS001G038082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P02AtanDown ^ 2) 0 5 q11EdgeS001G038082P02AtanH1 q11EdgeS001G038082P02AtanH0 q11EdgeS001G038082P02AtanH1_exact hBridge33
theorem q11EdgeS001G038082P02AtanP0_exact : (q11EdgeS001G038082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G038082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G038082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a37a645e1bcd1651 : q11EdgeS001G038082P02AtanP1 = N3.frac (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G038082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P02AtanP1_exact : (q11EdgeS001G038082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G038082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G038082P02AtanP1 = N3.frac (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a37a645e1bcd1651
  have hBridge2 : q11EdgeS001G038082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082P02AtanDown = N3.frac (79715849949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79715849949 : Int) * (79715849949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6354616733091483302601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanDown) = N3.frac (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P02AtanDown ^ 2) = (q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanDown) := pow_two q11EdgeS001G038082P02AtanDown
  have hBridge10 : (q11EdgeS001G038082P02AtanDown ^ 2) = N3.frac (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6354616733091483302601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6354616733091483302601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P02AtanP0 * (q11EdgeS001G038082P02AtanDown ^ 2)) = N3.frac (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6354616733091483302601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6354616733091483302601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P02AtanP0 * (q11EdgeS001G038082P02AtanDown ^ 2)) = q11EdgeS001G038082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P02AtanDown ^ 2) 0 q11EdgeS001G038082P02AtanP0 q11EdgeS001G038082P02AtanP1 q11EdgeS001G038082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0649882385dac5b0 : q11EdgeS001G038082P02AtanP2 = N3.frac (40381153824486275940005203239720786133365201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G038082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P02AtanP2_exact : (q11EdgeS001G038082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G038082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G038082P02AtanP2 = N3.frac (40381153824486275940005203239720786133365201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0649882385dac5b0
  have hBridge2 : q11EdgeS001G038082P02AtanP1 = N3.frac (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a37a645e1bcd1651
  have hBridge3 : q11EdgeS001G038082P02AtanDown = N3.frac (79715849949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79715849949 : Int) * (79715849949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6354616733091483302601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanDown) = N3.frac (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P02AtanDown ^ 2) = (q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanDown) := pow_two q11EdgeS001G038082P02AtanDown
  have hBridge10 : (q11EdgeS001G038082P02AtanDown ^ 2) = N3.frac (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6354616733091483302601 : Int) * (6354616733091483302601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (40381153824486275940005203239720786133365201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P02AtanP1 * (q11EdgeS001G038082P02AtanDown ^ 2)) = N3.frac (40381153824486275940005203239720786133365201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40381153824486275940005203239720786133365201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (40381153824486275940005203239720786133365201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P02AtanP1 * (q11EdgeS001G038082P02AtanDown ^ 2)) = q11EdgeS001G038082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P02AtanDown ^ 2) 1 q11EdgeS001G038082P02AtanP1 q11EdgeS001G038082P02AtanP2 q11EdgeS001G038082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5b63c21b1cc35fc6 : q11EdgeS001G038082P02AtanP3 = N3.frac (256606755794621635531915375039386599540490758095096586425526187801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G038082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P02AtanP3_exact : (q11EdgeS001G038082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G038082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G038082P02AtanP3 = N3.frac (256606755794621635531915375039386599540490758095096586425526187801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5b63c21b1cc35fc6
  have hBridge2 : q11EdgeS001G038082P02AtanP2 = N3.frac (40381153824486275940005203239720786133365201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0649882385dac5b0
  have hBridge3 : q11EdgeS001G038082P02AtanDown = N3.frac (79715849949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79715849949 : Int) * (79715849949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6354616733091483302601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanDown) = N3.frac (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P02AtanDown ^ 2) = (q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanDown) := pow_two q11EdgeS001G038082P02AtanDown
  have hBridge10 : (q11EdgeS001G038082P02AtanDown ^ 2) = N3.frac (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40381153824486275940005203239720786133365201 : Int) * (6354616733091483302601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (256606755794621635531915375039386599540490758095096586425526187801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P02AtanP2 * (q11EdgeS001G038082P02AtanDown ^ 2)) = N3.frac (256606755794621635531915375039386599540490758095096586425526187801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (256606755794621635531915375039386599540490758095096586425526187801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (256606755794621635531915375039386599540490758095096586425526187801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P02AtanP2 * (q11EdgeS001G038082P02AtanDown ^ 2)) = q11EdgeS001G038082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P02AtanDown ^ 2) 2 q11EdgeS001G038082P02AtanP2 q11EdgeS001G038082P02AtanP3 q11EdgeS001G038082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cd73b8579025d25e : q11EdgeS001G038082P02AtanP4 = N3.frac (1630637584196822590044757079056924367343825289002143096925686982680223635322248837770401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G038082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P02AtanP4_exact : (q11EdgeS001G038082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G038082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G038082P02AtanP4 = N3.frac (1630637584196822590044757079056924367343825289002143096925686982680223635322248837770401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd73b8579025d25e
  have hBridge2 : q11EdgeS001G038082P02AtanP3 = N3.frac (256606755794621635531915375039386599540490758095096586425526187801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5b63c21b1cc35fc6
  have hBridge3 : q11EdgeS001G038082P02AtanDown = N3.frac (79715849949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79715849949 : Int) * (79715849949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6354616733091483302601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanDown) = N3.frac (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P02AtanDown ^ 2) = (q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanDown) := pow_two q11EdgeS001G038082P02AtanDown
  have hBridge10 : (q11EdgeS001G038082P02AtanDown ^ 2) = N3.frac (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (256606755794621635531915375039386599540490758095096586425526187801 : Int) * (6354616733091483302601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1630637584196822590044757079056924367343825289002143096925686982680223635322248837770401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P02AtanP3 * (q11EdgeS001G038082P02AtanDown ^ 2)) = N3.frac (1630637584196822590044757079056924367343825289002143096925686982680223635322248837770401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1630637584196822590044757079056924367343825289002143096925686982680223635322248837770401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1630637584196822590044757079056924367343825289002143096925686982680223635322248837770401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P02AtanP3 * (q11EdgeS001G038082P02AtanDown ^ 2)) = q11EdgeS001G038082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P02AtanDown ^ 2) 3 q11EdgeS001G038082P02AtanP3 q11EdgeS001G038082P02AtanP4 q11EdgeS001G038082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e322eec70b3e0e07 : q11EdgeS001G038082P02AtanP5 = N3.frac (10362076878145001307678454090043112526235412437323665048107070691933586196247193856534130169293503152844113001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G038082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P02AtanP5_exact : (q11EdgeS001G038082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G038082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G038082P02AtanP5 = N3.frac (10362076878145001307678454090043112526235412437323665048107070691933586196247193856534130169293503152844113001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e322eec70b3e0e07
  have hBridge2 : q11EdgeS001G038082P02AtanP4 = N3.frac (1630637584196822590044757079056924367343825289002143096925686982680223635322248837770401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd73b8579025d25e
  have hBridge3 : q11EdgeS001G038082P02AtanDown = N3.frac (79715849949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79715849949 : Int) * (79715849949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6354616733091483302601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanDown) = N3.frac (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P02AtanDown ^ 2) = (q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanDown) := pow_two q11EdgeS001G038082P02AtanDown
  have hBridge10 : (q11EdgeS001G038082P02AtanDown ^ 2) = N3.frac (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1630637584196822590044757079056924367343825289002143096925686982680223635322248837770401 : Int) * (6354616733091483302601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (10362076878145001307678454090043112526235412437323665048107070691933586196247193856534130169293503152844113001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P02AtanP4 * (q11EdgeS001G038082P02AtanDown ^ 2)) = N3.frac (10362076878145001307678454090043112526235412437323665048107070691933586196247193856534130169293503152844113001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10362076878145001307678454090043112526235412437323665048107070691933586196247193856534130169293503152844113001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (10362076878145001307678454090043112526235412437323665048107070691933586196247193856534130169293503152844113001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P02AtanP4 * (q11EdgeS001G038082P02AtanDown ^ 2)) = q11EdgeS001G038082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P02AtanDown ^ 2) 4 q11EdgeS001G038082P02AtanP4 q11EdgeS001G038082P02AtanP5 q11EdgeS001G038082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1caa496b2a18d0ca : q11EdgeS001G038082P02AtanP6 = N3.frac (65847027119440584324698550302346140270944753535746763438954161190749401337728098600812983565567037934613257924012431276451921215601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G038082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P02AtanP6_exact : (q11EdgeS001G038082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G038082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G038082P02AtanP6 = N3.frac (65847027119440584324698550302346140270944753535746763438954161190749401337728098600812983565567037934613257924012431276451921215601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1caa496b2a18d0ca
  have hBridge2 : q11EdgeS001G038082P02AtanP5 = N3.frac (10362076878145001307678454090043112526235412437323665048107070691933586196247193856534130169293503152844113001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e322eec70b3e0e07
  have hBridge3 : q11EdgeS001G038082P02AtanDown = N3.frac (79715849949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79715849949 : Int) * (79715849949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6354616733091483302601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanDown) = N3.frac (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P02AtanDown ^ 2) = (q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanDown) := pow_two q11EdgeS001G038082P02AtanDown
  have hBridge10 : (q11EdgeS001G038082P02AtanDown ^ 2) = N3.frac (6354616733091483302601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10362076878145001307678454090043112526235412437323665048107070691933586196247193856534130169293503152844113001 : Int) * (6354616733091483302601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (65847027119440584324698550302346140270944753535746763438954161190749401337728098600812983565567037934613257924012431276451921215601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P02AtanP5 * (q11EdgeS001G038082P02AtanDown ^ 2)) = N3.frac (65847027119440584324698550302346140270944753535746763438954161190749401337728098600812983565567037934613257924012431276451921215601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65847027119440584324698550302346140270944753535746763438954161190749401337728098600812983565567037934613257924012431276451921215601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (65847027119440584324698550302346140270944753535746763438954161190749401337728098600812983565567037934613257924012431276451921215601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P02AtanP5 * (q11EdgeS001G038082P02AtanDown ^ 2)) = q11EdgeS001G038082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P02AtanDown ^ 2) 5 q11EdgeS001G038082P02AtanP5 q11EdgeS001G038082P02AtanP6 q11EdgeS001G038082P02AtanP5_exact hBridge19
def q11EdgeS001G038082P02AtanSeries : QI := ⟨((1243333012760485106555547075197403081530788073092306599977327700681213838026476511393251804916465134192892435554323316879464276760389266733654842677554884842739 : Rat) / (5005 * 2 ^ 520)), ((1243333012776113499819713365931145029050273401385773717093762421060939429402635424568646534778162346321903652153627554606160269697847029975164006972138135022349 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G038082P02AtanShifted : QI := ⟨((1243333012760485106555547075197403081530788073092306599977327700681213838026476511393251804916465134192892435554323316879464276760389266733654842677554884842739 : Rat) / (5005 * 2 ^ 520)), ((1243333012776113499819713365931145029050273401385773717093762421060939429402635424568646534778162346321903652153627554606160269697847029975164006972138135022349 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G038082P02AtanPositive : QI := ⟨((490982482078630487209014755304009279171159339079417916975643434779235431217702353540504025542259448746210317665932125667545663348342931846956711632014885418151955990114312423 : Rat) / (95462799072265625 * 2 ^ 520)), ((490982482078928575155907723891047819087735655188922102647402439936186738520391088304764390817527247808580517710622843132867192985369597867878393096580729089670564703817326361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G038082P02AtanValue : QI := ⟨((205941526323 : Rat) / 137438953472), ((823766105293 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e6ff77c87ff4d433 : q11EdgeS001G038082P02AtanSeries.lo = N3.frac (1243333012760485106555547075197403081530788073092306599977327700681213838026476511393251804916465134192892435554323316879464276760389266733654842677554884842739) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2ebad8efd0182684 : q11EdgeS001G038082P02AtanSeries.hi = N3.frac (1243333012776113499819713365931145029050273401385773717093762421060939429402635424568646534778162346321903652153627554606160269697847029975164006972138135022349) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P02AtanSeries_exact : atser q11EdgeS001G038082P02AtanRatio = q11EdgeS001G038082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G038082P02AtanRatio q11EdgeS001G038082P02AtanDown q11EdgeS001G038082P02AtanUp q11EdgeS001G038082P02AtanH0 q11EdgeS001G038082P02AtanP6 q11EdgeS001G038082P02AtanSeries
    q11EdgeS001G038082P02AtanDown_exact q11EdgeS001G038082P02AtanUp_exact q11EdgeS001G038082P02AtanH0_exact q11EdgeS001G038082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P02AtanDown = N3.frac (79715849949) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G038082P02AtanUp = N3.frac (39857924975) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G038082P02AtanH0 = N3.frac (992429759298039461457087170260167931430446736705465677485225387649800516847943532900961805830912710885530245820309594858917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4b21d435899aa335
  have hBridge7 : q11EdgeS001G038082P02AtanP6 = N3.frac (65847027119440584324698550302346140270944753535746763438954161190749401337728098600812983565567037934613257924012431276451921215601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1caa496b2a18d0ca
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (79715849949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79715849949 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G038082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (79715849949 : Int) * (992429759298039461457087170260167931430446736705465677485225387649800516847943532900961805830912710885530245820309594858917 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (79112381777124701279393929767072562113451212993249612554581854666336855760833313117958015991397110926667747991112884080498409396645233 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanH0) = N3.frac (79112381777124701279393929767072562113451212993249612554581854666336855760833313117958015991397110926667747991112884080498409396645233) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (79715849949 : Int) * (65847027119440584324698550302346140270944753535746763438954161190749401337728098600812983565567037934613257924012431276451921215601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5249051733441059320848551130559653500497938177324376201962069134970938443899912980623484647323744999096021342016610215644315888735618993854349 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanP6) = N3.frac (5249051733441059320848551130559653500497938177324376201962069134970938443899912980623484647323744999096021342016610215644315888735618993854349) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5249051733441059320848551130559653500497938177324376201962069134970938443899912980623484647323744999096021342016610215644315888735618993854349 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5249051733441059320848551130559653500497938177324376201962069134970938443899912980623484647323744999096021342016610215644315888735618993854349 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanP6) / (13 : Rat)) = N3.frac (5249051733441059320848551130559653500497938177324376201962069134970938443899912980623484647323744999096021342016610215644315888735618993854349) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((79112381777124701279393929767072562113451212993249612554581854666336855760833313117958015991397110926667747991112884080498409396645233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5249051733441059320848551130559653500497938177324376201962069134970938443899912980623484647323744999096021342016610215644315888735618993854349 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1243333012760485106555547075197403081530788073092306599977327700681213838026476511393251804916465134192892435554323316879464276760389266733654842677554884842739 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanH0) - ((q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanP6) / (13 : Rat))) = N3.frac (1243333012760485106555547075197403081530788073092306599977327700681213838026476511393251804916465134192892435554323316879464276760389266733654842677554884842739) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((79112381777124701279393929767072562113451212993249612554581854666336855760833313117958015991397110926667747991112884080498409396645233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5249051733441059320848551130559653500497938177324376201962069134970938443899912980623484647323744999096021342016610215644315888735618993854349 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1243333012760489148325381824813080134915158604025501983389724240450889348819710439015853607849460214276070874837972620815897629550255312856889169104180152691469 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanH0) + ((q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanP6) / (13 : Rat))) = N3.frac (1243333012760489148325381824813080134915158604025501983389724240450889348819710439015853607849460214276070874837972620815897629550255312856889169104180152691469) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((39857924975 : Int) * 1099511627776 - (79715849949 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G038082P02AtanUp - q11EdgeS001G038082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1243333012760489148325381824813080134915158604025501983389724240450889348819710439015853607849460214276070874837972620815897629550255312856889169104180152691469 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1243333012776113499819713365931145029050273401385773717093762421060939429402635424568646534778162346321903652153627554606160269697847029975164006972138135022349 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanH0) + ((q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G038082P02AtanUp - q11EdgeS001G038082P02AtanDown)) = N3.frac (1243333012776113499819713365931145029050273401385773717093762421060939429402635424568646534778162346321903652153627554606160269697847029975164006972138135022349) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G038082P02AtanSeries.lo = N3.frac (1243333012760485106555547075197403081530788073092306599977327700681213838026476511393251804916465134192892435554323316879464276760389266733654842677554884842739) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6ff77c87ff4d433
  have hBridge52 : q11EdgeS001G038082P02AtanSeries.hi = N3.frac (1243333012776113499819713365931145029050273401385773717093762421060939429402635424568646534778162346321903652153627554606160269697847029975164006972138135022349) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ebad8efd0182684
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1243333012760485106555547075197403081530788073092306599977327700681213838026476511393251804916465134192892435554323316879464276760389266733654842677554884842739 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1243333012760485106555547075197403081530788073092306599977327700681213838026476511393251804916465134192892435554323316879464276760389266733654842677554884842739 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanH0) - ((q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanP6) / (13 : Rat))) = q11EdgeS001G038082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1243333012776113499819713365931145029050273401385773717093762421060939429402635424568646534778162346321903652153627554606160269697847029975164006972138135022349 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1243333012776113499819713365931145029050273401385773717093762421060939429402635424568646534778162346321903652153627554606160269697847029975164006972138135022349 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanH0) + ((q11EdgeS001G038082P02AtanDown * q11EdgeS001G038082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G038082P02AtanUp - q11EdgeS001G038082P02AtanDown)) = q11EdgeS001G038082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8e6506cbd7e5e395 : q11EdgeS001G038082P02AtanShifted.lo = N3.frac (1243333012760485106555547075197403081530788073092306599977327700681213838026476511393251804916465134192892435554323316879464276760389266733654842677554884842739) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0fe9cda48b2e1237 : q11EdgeS001G038082P02AtanShifted.hi = N3.frac (1243333012776113499819713365931145029050273401385773717093762421060939429402635424568646534778162346321903652153627554606160269697847029975164006972138135022349) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P02AtanShifted_exact : atanS q11EdgeS001G038082P02AtanReduced = q11EdgeS001G038082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G038082P02AtanReduced q11EdgeS001G038082P02AtanRatio q11EdgeS001G038082P02AtanIndex q11EdgeS001G038082P02AtanSeries q11EdgeS001G038082P02AtanShifted
    q11EdgeS001G038082P02AtanIndex_exact q11EdgeS001G038082P02AtanRatio_exact q11EdgeS001G038082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P02AtanSeries.lo = N3.frac (1243333012760485106555547075197403081530788073092306599977327700681213838026476511393251804916465134192892435554323316879464276760389266733654842677554884842739) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6ff77c87ff4d433
  have hBridge5 : q11EdgeS001G038082P02AtanSeries.hi = N3.frac (1243333012776113499819713365931145029050273401385773717093762421060939429402635424568646534778162346321903652153627554606160269697847029975164006972138135022349) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ebad8efd0182684
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1243333012760485106555547075197403081530788073092306599977327700681213838026476511393251804916465134192892435554323316879464276760389266733654842677554884842739 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1243333012760485106555547075197403081530788073092306599977327700681213838026476511393251804916465134192892435554323316879464276760389266733654842677554884842739 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G038082P02AtanSeries.lo) = N3.frac (1243333012760485106555547075197403081530788073092306599977327700681213838026476511393251804916465134192892435554323316879464276760389266733654842677554884842739) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1243333012776113499819713365931145029050273401385773717093762421060939429402635424568646534778162346321903652153627554606160269697847029975164006972138135022349 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1243333012776113499819713365931145029050273401385773717093762421060939429402635424568646534778162346321903652153627554606160269697847029975164006972138135022349 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G038082P02AtanSeries.hi) = N3.frac (1243333012776113499819713365931145029050273401385773717093762421060939429402635424568646534778162346321903652153627554606160269697847029975164006972138135022349) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G038082P02AtanShifted.lo = N3.frac (1243333012760485106555547075197403081530788073092306599977327700681213838026476511393251804916465134192892435554323316879464276760389266733654842677554884842739) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e6506cbd7e5e395
  have hBridge17 : q11EdgeS001G038082P02AtanShifted.hi = N3.frac (1243333012776113499819713365931145029050273401385773717093762421060939429402635424568646534778162346321903652153627554606160269697847029975164006972138135022349) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fe9cda48b2e1237
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1243333012760485106555547075197403081530788073092306599977327700681213838026476511393251804916465134192892435554323316879464276760389266733654842677554884842739 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1243333012760485106555547075197403081530788073092306599977327700681213838026476511393251804916465134192892435554323316879464276760389266733654842677554884842739 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G038082P02AtanSeries.lo) = q11EdgeS001G038082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1243333012776113499819713365931145029050273401385773717093762421060939429402635424568646534778162346321903652153627554606160269697847029975164006972138135022349 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1243333012776113499819713365931145029050273401385773717093762421060939429402635424568646534778162346321903652153627554606160269697847029975164006972138135022349 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G038082P02AtanSeries.hi) = q11EdgeS001G038082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G038082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6502d1ff557081aa : q11EdgeS001G038082P02AtanPositive.lo = N3.frac (490982482078630487209014755304009279171159339079417916975643434779235431217702353540504025542259448746210317665932125667545663348342931846956711632014885418151955990114312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73382cd860b0cbd0 : q11EdgeS001G038082P02AtanPositive.hi = N3.frac (490982482078928575155907723891047819087735655188922102647402439936186738520391088304764390817527247808580517710622843132867192985369597867878393096580729089670564703817326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P02AtanPositive_exact : atanP q11EdgeS001G038082P02AtanMagnitude = q11EdgeS001G038082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G038082P02AtanMagnitude q11EdgeS001G038082P02AtanReduced q11EdgeS001G038082P02AtanShifted q11EdgeS001G038082P02AtanPositive
    q11EdgeS001G038082P02AtanReduced_exact q11EdgeS001G038082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P02AtanMagnitude = N3.frac (2380046570514168885941) (172556097175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt7 : (1 : Int) * 172556097175000000000 < (2380046570514168885941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2207490473339168885940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G038082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G038082P02AtanShifted.lo = N3.frac (1243333012760485106555547075197403081530788073092306599977327700681213838026476511393251804916465134192892435554323316879464276760389266733654842677554884842739) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e6506cbd7e5e395
  have hBridge24 : q11EdgeS001G038082P02AtanShifted.hi = N3.frac (1243333012776113499819713365931145029050273401385773717093762421060939429402635424568646534778162346321903652153627554606160269697847029975164006972138135022349) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fe9cda48b2e1237
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1243333012776113499819713365931145029050273401385773717093762421060939429402635424568646534778162346321903652153627554606160269697847029975164006972138135022349 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (490982482078630487209014755304009279171159339079417916975643434779235431217702353540504025542259448746210317665932125667545663348342931846956711632014885418151955990114312423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082P02AtanShifted.hi) = N3.frac (490982482078630487209014755304009279171159339079417916975643434779235431217702353540504025542259448746210317665932125667545663348342931846956711632014885418151955990114312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1243333012760485106555547075197403081530788073092306599977327700681213838026476511393251804916465134192892435554323316879464276760389266733654842677554884842739 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (490982482078928575155907723891047819087735655188922102647402439936186738520391088304764390817527247808580517710622843132867192985369597867878393096580729089670564703817326361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082P02AtanShifted.lo) = N3.frac (490982482078928575155907723891047819087735655188922102647402439936186738520391088304764390817527247808580517710622843132867192985369597867878393096580729089670564703817326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G038082P02AtanPositive.lo = N3.frac (490982482078630487209014755304009279171159339079417916975643434779235431217702353540504025542259448746210317665932125667545663348342931846956711632014885418151955990114312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6502d1ff557081aa
  have hBridge46 : q11EdgeS001G038082P02AtanPositive.hi = N3.frac (490982482078928575155907723891047819087735655188922102647402439936186738520391088304764390817527247808580517710622843132867192985369597867878393096580729089670564703817326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73382cd860b0cbd0
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (490982482078630487209014755304009279171159339079417916975643434779235431217702353540504025542259448746210317665932125667545663348342931846956711632014885418151955990114312423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (490982482078630487209014755304009279171159339079417916975643434779235431217702353540504025542259448746210317665932125667545663348342931846956711632014885418151955990114312423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082P02AtanShifted.hi) = q11EdgeS001G038082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (490982482078928575155907723891047819087735655188922102647402439936186738520391088304764390817527247808580517710622843132867192985369597867878393096580729089670564703817326361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (490982482078928575155907723891047819087735655188922102647402439936186738520391088304764390817527247808580517710622843132867192985369597867878393096580729089670564703817326361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082P02AtanShifted.lo) = q11EdgeS001G038082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G038082P02AtanValue_exact : atanI q11EdgeS001G038082P02AtanArgument = q11EdgeS001G038082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G038082P02AtanArgument q11EdgeS001G038082P02AtanMagnitude q11EdgeS001G038082P02AtanPositive q11EdgeS001G038082P02AtanValue
    q11EdgeS001G038082P02AtanMagnitude_exact q11EdgeS001G038082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P02AtanArgument = N3.frac (2380046570514168885941) (172556097175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt7 : (0 : Int) * 172556097175000000000 ≤ (2380046570514168885941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2380046570514168885941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G038082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082P02AtanPositive.lo = N3.frac (490982482078630487209014755304009279171159339079417916975643434779235431217702353540504025542259448746210317665932125667545663348342931846956711632014885418151955990114312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6502d1ff557081aa
  have hBridge10 : q11EdgeS001G038082P02AtanPositive.hi = N3.frac (490982482078928575155907723891047819087735655188922102647402439936186738520391088304764390817527247808580517710622843132867192985369597867878393096580729089670564703817326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73382cd860b0cbd0
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1647532210584 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (490982482078630487209014755304009279171159339079417916975643434779235431217702353540504025542259448746210317665932125667545663348342931846956711632014885418151955990114312423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 139133539173989500137721240877666787818921840226799475644784784965191918109004121878459483110850127484564671325344299438342682060330865827621342067509590008901416527748661248 rfl
  have hInt13 : (490982482078630487209014755304009279171159339079417916975643434779235431217702353540504025542259448746210317665932125667545663348342931846956711632014885418151955990114312423 : Int) * 1099511627776 < ((1647532210584 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 188532860676414301050599047774775887317964028582111309782492680981231074911103801065355853130972878646239085755824463669679965319912262017016843544186947591098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G038082P02AtanPositive.lo) = N3.frac (1647532210584) 1099511627776 := root129_rdn_cert (1647532210584 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1647532210586 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (490982482078928575155907723891047819087735655188922102647402439936186738520391088304764390817527247808580517710622843132867192985369597867878393096580729089670564703817326361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 139218303032279431732980711146400683172514623658968483523417572969255627198730051424688208252572321206399621017163418755736032061994596898741596857986769087319828135344603135 rfl
  have hInt17 : (490982482078928575155907723891047819087735655188922102647402439936186738520391088304764390817527247808580517710622843132867192985369597867878393096580729089670564703817326361 : Int) * 1099511627776 ≤ (1647532210586 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 188448096818124369455339577506041991964371245149942301903859892977167365821377871519127127989250684924404136064005344352286615318248530945896588753709768512680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G038082P02AtanPositive.hi) = N3.frac (1647532210586) 1099511627776 := root129_rup_cert (1647532210586 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G038082P02AtanValue.lo = N3.frac (205941526323) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G038082P02AtanValue.hi = N3.frac (823766105293) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1647532210584 : Int) * 137438953472 = (205941526323 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G038082P02AtanPositive.lo) = q11EdgeS001G038082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1647532210586 : Int) * 549755813888 = (823766105293 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G038082P02AtanPositive.hi) = q11EdgeS001G038082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G038082P02 : EV := ⟨⟨((-518128936233 : Rat) / 1099511627776), ((-259064468115 : Rat) / 549755813888)⟩, ⟨((176738396997 : Rat) / 274877906944), ((706953587989 : Rat) / 1099511627776)⟩, ⟨((205941526323 : Rat) / 137438953472), ((823766105293 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G038082P02AtU_exact : edge q11EdgeS001G038082P02U q11EdgeS001G038082Y = q11EdgeS001G038082P02 := by
  refine q11Edge082_exact q11EdgeS001G038082P02U q11EdgeS001G038082Y q11EdgeS001G038082P02LogArgument q11EdgeS001G038082P02AtanArgument q11EdgeS001G038082P02LogValue q11EdgeS001G038082P02AtanValue q11EdgeS001G038082P02
    q11EdgeS001G038082P02LogArgument_exact q11EdgeS001G038082P02AtanArgument_exact q11EdgeS001G038082P02LogValue_exact q11EdgeS001G038082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P02U = N3.frac (2380046570514168885941) (1254542340027424045000) := rfl
  have hBridge5 : q11EdgeS001G038082Y = N3.frac (34511219435000000) (250908468005484809) := rfl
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
  have hInt17 : 0 < (1254542340027424045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1254542340027424044999 rfl
  have hInt18 : (0 : Int) * 1254542340027424045000 ≤ (2380046570514168885941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2380046570514168885941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G038082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250908468005484809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250908468005484808 rfl
  have hInt22 : (0 : Int) * 250908468005484809 ≤ (34511219435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34511219435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G038082P02LogValue.lo = N3.frac (176738396997) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G038082P02LogValue.hi = N3.frac (706953587989) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (176738396997 : Int) * (274877906944 : Int) = (176738396997 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P02LogValue.lo) = N3.frac (176738396997) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (706953587989 : Int) * (1099511627776 : Int) = (706953587989 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P02LogValue.hi) = N3.frac (706953587989) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G038082P02AtanValue.lo = N3.frac (205941526323) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G038082P02AtanValue.hi = N3.frac (823766105293) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((176738396997 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-98139509947 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P02LogValue.lo) - (1 : Rat)) = N3.frac (-98139509947) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344845972599366273049538068480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2380046570514168885941 : Int) * (-98139509947 : Int) * (344845972599366273049538068480000 : Int) = (-233576604081298514286244677955127 : Int) * 1254542340027424045000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P02LogValue.lo) - (1 : Rat))) = N3.frac (-233576604081298514286244677955127) (344845972599366273049538068480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (41447833245116138587684864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34511219435000000 : Int) * (205941526323 : Int) * (41447833245116138587684864 : Int) = (8542419718403703951328125 : Int) * 250908468005484809 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G038082Y * q11EdgeS001G038082P02AtanValue.lo) = N3.frac (8542419718403703951328125) (41447833245116138587684864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344845972599366273049538068480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (41447833245116138587684864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344845972599366273049538068480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-233576604081298514286244677955127 : Int) * 41447833245116138587684864 + (8542419718403703951328125 : Int) * 344845972599366273049538068480000) * (344845972599366273049538068480000 : Int) = (-162503672024179697411194677955127 : Int) * 344845972599366273049538068480000 * 41447833245116138587684864 := rfl
  have hBridge57 : ((q11EdgeS001G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P02AtanValue.lo)) = N3.frac (-162503672024179697411194677955127) (344845972599366273049538068480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((706953587989 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-392558039787 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P02LogValue.hi) - (1 : Rat)) = N3.frac (-392558039787) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1379383890397465092198152273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2380046570514168885941 : Int) * (-392558039787 : Int) * (1379383890397465092198152273920000 : Int) = (-934306416322814010574464542934567 : Int) * 1254542340027424045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P02LogValue.hi) - (1 : Rat))) = N3.frac (-934306416322814010574464542934567) (1379383890397465092198152273920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2155287328746039206559612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (34511219435000000 : Int) * (823766105293 : Int) * (2155287328746039206559612928 : Int) = (444205825357531843272734375 : Int) * 250908468005484809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G038082Y * q11EdgeS001G038082P02AtanValue.hi) = N3.frac (444205825357531843272734375) (2155287328746039206559612928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1379383890397465092198152273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2155287328746039206559612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1379383890397465092198152273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-934306416322814010574464542934567 : Int) * 2155287328746039206559612928 + (444205825357531843272734375 : Int) * 1379383890397465092198152273920000) * (1379383890397465092198152273920000 : Int) = (-650014688093993630879914542934567 : Int) * 1379383890397465092198152273920000 * 2155287328746039206559612928 := rfl
  have hBridge77 : ((q11EdgeS001G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P02AtanValue.hi)) = N3.frac (-650014688093993630879914542934567) (1379383890397465092198152273920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344845972599366273049538068480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-518128936233 : Int) * 344845972599366273049538068480000 ≤ (-162503672024179697411194677955127 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 260861013381182770310116381032448 rfl
  have hInt80 : (-162503672024179697411194677955127 : Int) * 1099511627776 < ((-518128936233 : Int)+1) * 344845972599366273049538068480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83984959218183502739421687447551 rfl
  have hBridge81 : (rdn ((q11EdgeS001G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P02AtanValue.lo))) = N3.frac (-518128936233) 1099511627776 := root129_rdn_cert (-518128936233 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1379383890397465092198152273920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-518128936230 : Int)-1) * 1379383890397465092198152273920000 < (-650014688093993630879914542934567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1281020022233636864162522367787007 rfl
  have hInt84 : (-650014688093993630879914542934567 : Int) * 1099511627776 ≤ (-518128936230 : Int) * 1379383890397465092198152273920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98363868163828228035629906132992 rfl
  have hBridge85 : (rup ((q11EdgeS001G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P02AtanValue.hi))) = N3.frac (-518128936230) 1099511627776 := root129_rup_cert (-518128936230 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G038082P02.g.lo = N3.frac (-518128936233) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-518128936233 : Int) * 1099511627776 = (-518128936233 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P02AtanValue.lo))) = q11EdgeS001G038082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G038082P02.g.hi = N3.frac (-259064468115) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-518128936230 : Int) * 549755813888 = (-259064468115 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P02AtanValue.hi))) = q11EdgeS001G038082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G038082P02.l.lo = N3.frac (176738396997) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (176738396997 : Int) * 274877906944 = (176738396997 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P02LogValue.lo) = q11EdgeS001G038082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G038082P02.l.hi = N3.frac (706953587989) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (706953587989 : Int) * 1099511627776 = (706953587989 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P02LogValue.hi) = q11EdgeS001G038082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G038082P02.a.lo = N3.frac (205941526323) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (205941526323 : Int) * 137438953472 = (205941526323 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G038082P02AtanValue.lo = q11EdgeS001G038082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G038082P02.a.hi = N3.frac (823766105293) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (823766105293 : Int) * 549755813888 = (823766105293 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G038082P02AtanValue.hi = q11EdgeS001G038082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G038082P02_exact : edge (q11EdgeS001G038082X - pinnedEdge 2) q11EdgeS001G038082Y = q11EdgeS001G038082P02 := by
  rw [q11EdgeS001G038082P02U_exact]
  exact q11EdgeS001G038082P02AtU_exact

end Li2Lean.P0.Q11Data
end
