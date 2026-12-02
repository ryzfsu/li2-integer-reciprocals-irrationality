/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G028.Coordinates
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
def q11EdgeS003G028082P04U : Rat := ((325659999717376383691 : Rat) / 206243057412379045000)
def q11EdgeS003G028082P04LogArgument : Rat := ((112602278891172976282398228495576850783481 : Rat) / 42536198730805878937137606755112025000000)
def q11EdgeS003G028082P04AtanArgument : Rat := ((325659999717376383691 : Rat) / 80918746130000000000)
theorem q11EdgeS003G028082P04U_exact : q11EdgeS003G028082X - pinnedEdge 4 = q11EdgeS003G028082P04U := by
  have hBridge1 : q11EdgeS003G028082X = N3.frac (480342292776660667441) (206243057412379045000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((480342292776660667441 : Int) * 32 - (24 : Int) * 206243057412379045000) * (206243057412379045000 : Int) = (325659999717376383691 : Int) * 206243057412379045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G028082X - pinnedEdge 4) = N3.frac (325659999717376383691) (206243057412379045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G028082P04U = N3.frac (325659999717376383691) (206243057412379045000) := rfl
  have hInt9 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (325659999717376383691 : Int) * 206243057412379045000 = (325659999717376383691 : Int) * 206243057412379045000 := rfl
  have hBridge12 : (q11EdgeS003G028082X - pinnedEdge 4) = q11EdgeS003G028082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G028082P04LogArgument_exact : q11EdgeS003G028082P04U ^ 2 + q11EdgeS003G028082Y ^ 2 = q11EdgeS003G028082P04LogArgument := by
  have hBridge1 : q11EdgeS003G028082P04U = N3.frac (325659999717376383691) (206243057412379045000) := rfl
  have hInt2 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (325659999717376383691 : Int) * (325659999717376383691 : Int) * (42536198730805878937137606755112025000000 : Int) = (106054435415921586305498228495576850783481 : Int) * 206243057412379045000 * 206243057412379045000 := rfl
  have hBridge6 : (q11EdgeS003G028082P04U * q11EdgeS003G028082P04U) = N3.frac (106054435415921586305498228495576850783481) (42536198730805878937137606755112025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P04U ^ 2) = (q11EdgeS003G028082P04U * q11EdgeS003G028082P04U) := pow_two q11EdgeS003G028082P04U
  have hBridge8 : (q11EdgeS003G028082P04U ^ 2) = N3.frac (106054435415921586305498228495576850783481) (42536198730805878937137606755112025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
  have hInt10 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1701447949232235157485504270204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16183749226000000 : Int) * (16183749226000000 : Int) * (1701447949232235157485504270204481 : Int) = (261913739010055599076000000000000 : Int) * 41248611482475809 * 41248611482475809 := rfl
  have hBridge14 : (q11EdgeS003G028082Y * q11EdgeS003G028082Y) = N3.frac (261913739010055599076000000000000) (1701447949232235157485504270204481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G028082Y ^ 2) = (q11EdgeS003G028082Y * q11EdgeS003G028082Y) := pow_two q11EdgeS003G028082Y
  have hBridge16 : (q11EdgeS003G028082Y ^ 2) = N3.frac (261913739010055599076000000000000) (1701447949232235157485504270204481) := hBridge15.trans hBridge14
  have hInt17 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1701447949232235157485504270204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((106054435415921586305498228495576850783481 : Int) * 1701447949232235157485504270204481 + (261913739010055599076000000000000 : Int) * 42536198730805878937137606755112025000000) * (42536198730805878937137606755112025000000 : Int) = (112602278891172976282398228495576850783481 : Int) * 42536198730805878937137606755112025000000 * 1701447949232235157485504270204481 := rfl
  have hBridge21 : ((q11EdgeS003G028082P04U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = N3.frac (112602278891172976282398228495576850783481) (42536198730805878937137606755112025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G028082P04LogArgument = N3.frac (112602278891172976282398228495576850783481) (42536198730805878937137606755112025000000) := rfl
  have hInt23 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (112602278891172976282398228495576850783481 : Int) * 42536198730805878937137606755112025000000 = (112602278891172976282398228495576850783481 : Int) * 42536198730805878937137606755112025000000 := rfl
  have hBridge26 : ((q11EdgeS003G028082P04U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = q11EdgeS003G028082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G028082P04AtanArgument_exact : q11EdgeS003G028082P04U / q11EdgeS003G028082Y = q11EdgeS003G028082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G028082P04U = N3.frac (325659999717376383691) (206243057412379045000) := rfl
  have hBridge2 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16183749226000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (325659999717376383691 : Int) * 41248611482475809 * (80918746130000000000 : Int) = (325659999717376383691 : Int) * 206243057412379045000 * (16183749226000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G028082P04U / q11EdgeS003G028082Y) = N3.frac (325659999717376383691) (80918746130000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G028082P04AtanArgument = N3.frac (325659999717376383691) (80918746130000000000) := rfl
  have hInt10 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (325659999717376383691 : Int) * 80918746130000000000 = (325659999717376383691 : Int) * 80918746130000000000 := rfl
  have hBridge13 : (q11EdgeS003G028082P04U / q11EdgeS003G028082Y) = q11EdgeS003G028082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G028082P04LogK : Int := 1
def q11EdgeS003G028082P04LogDown : Rat := ((2842420807 : Rat) / 2147483648)
def q11EdgeS003G028082P04LogUp : Rat := ((1455319453185 : Rat) / 1099511627776)
def q11EdgeS003G028082P04LogY : Rat := ((694937159 : Rat) / 4989904455)
theorem q11EdgeS003G028082P04LogK_exact : logRed q11EdgeS003G028082P04LogArgument = q11EdgeS003G028082P04LogK := by
  have hBridge1 : q11EdgeS003G028082P04LogArgument = N3.frac (112602278891172976282398228495576850783481) (42536198730805878937137606755112025000000) := rfl
  have hInt2 : (42536198730805878937137606755112025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6868331284530183795214935901175964705079 : Int) * 112602278891172976282398228495576850783481 + (18181919821094075977569471099352523375370 : Int) * 42536198730805878937137606755112025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G028082P04LogArgument.num = (112602278891172976282398228495576850783481 : Int) ∧ q11EdgeS003G028082P04LogArgument.den = (42536198730805878937137606755112025000000 : Nat) := N3.canonical hInt2 (-6868331284530183795214935901175964705079) (18181919821094075977569471099352523375370) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 112602278891172976282398228495576850783481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (112602278891172976282398228495576850783481 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 112602278891172976282398228495576850783481 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 42536198730805878937137606755112025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (42536198730805878937137606755112025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 42536198730805878937137606755112025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (170144794923223515748550427020448100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (112602278891172976282398228495576850783481 : Int) * 1 * (170144794923223515748550427020448100000000 : Int) = (112602278891172976282398228495576850783481 : Int) * 42536198730805878937137606755112025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G028082P04LogArgument / pow2z (2 : Int)) = N3.frac (112602278891172976282398228495576850783481) (170144794923223515748550427020448100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (170144794923223515748550427020448100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170144794923223515748550427020448099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (112602278891172976282398228495576850783481 : Int) * 3 ≤ (4 : Int) * 170144794923223515748550427020448100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 342772343019375134147007022595061847649557 rfl
  have hBridge42 : (q11EdgeS003G028082P04LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (170144794923223515748550427020448100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170144794923223515748550427020448099999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (112602278891172976282398228495576850783481 : Int) * 3 < (2 : Int) * 170144794923223515748550427020448100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2482753172928102649906168554165647649556 rfl
  have hBridge46 : (q11EdgeS003G028082P04LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G028082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G028082P04LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 112602278891172976282398228495576850783481 : Int) - (Nat.log2 42536198730805878937137606755112025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS003G028082P04LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS003G028082P04LogDown_exact : rdn (q11EdgeS003G028082P04LogArgument / pow2z q11EdgeS003G028082P04LogK) = q11EdgeS003G028082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G028082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G028082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G028082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P04LogArgument = N3.frac (112602278891172976282398228495576850783481) (42536198730805878937137606755112025000000) := rfl
  have hInt10 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (85072397461611757874275213510224050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (112602278891172976282398228495576850783481 : Int) * 1 * (85072397461611757874275213510224050000000 : Int) = (112602278891172976282398228495576850783481 : Int) * 42536198730805878937137606755112025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P04LogArgument / pow2z q11EdgeS003G028082P04LogK) = N3.frac (112602278891172976282398228495576850783481) (85072397461611757874275213510224050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (85072397461611757874275213510224050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1455319453184 : Int) * 85072397461611757874275213510224050000000 ≤ (112602278891172976282398228495576850783481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35990409347107324206377181723180041568256 rfl
  have hInt18 : (112602278891172976282398228495576850783481 : Int) * 1099511627776 < ((1455319453184 : Int)+1) * 85072397461611757874275213510224050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49081988114504433667898031787044008431743 rfl
  have hBridge19 : (rdn (q11EdgeS003G028082P04LogArgument / pow2z q11EdgeS003G028082P04LogK)) = N3.frac (1455319453184) 1099511627776 := root129_rdn_cert (1455319453184 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G028082P04LogDown = N3.frac (2842420807) (2147483648) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1455319453184 : Int) * 2147483648 = (2842420807 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G028082P04LogArgument / pow2z q11EdgeS003G028082P04LogK)) = q11EdgeS003G028082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G028082P04LogUp_exact : rup (q11EdgeS003G028082P04LogArgument / pow2z q11EdgeS003G028082P04LogK) = q11EdgeS003G028082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G028082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G028082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G028082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P04LogArgument = N3.frac (112602278891172976282398228495576850783481) (42536198730805878937137606755112025000000) := rfl
  have hInt10 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (85072397461611757874275213510224050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (112602278891172976282398228495576850783481 : Int) * 1 * (85072397461611757874275213510224050000000 : Int) = (112602278891172976282398228495576850783481 : Int) * 42536198730805878937137606755112025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P04LogArgument / pow2z q11EdgeS003G028082P04LogK) = N3.frac (112602278891172976282398228495576850783481) (85072397461611757874275213510224050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (85072397461611757874275213510224050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1455319453185 : Int)-1) * 85072397461611757874275213510224050000000 < (112602278891172976282398228495576850783481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35990409347107324206377181723180041568255 rfl
  have hInt18 : (112602278891172976282398228495576850783481 : Int) * 1099511627776 ≤ (1455319453185 : Int) * 85072397461611757874275213510224050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49081988114504433667898031787044008431744 rfl
  have hBridge19 : (rup (q11EdgeS003G028082P04LogArgument / pow2z q11EdgeS003G028082P04LogK)) = N3.frac (1455319453185) 1099511627776 := root129_rup_cert (1455319453185 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G028082P04LogUp = N3.frac (1455319453185) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1455319453185 : Int) * 1099511627776 = (1455319453185 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G028082P04LogArgument / pow2z q11EdgeS003G028082P04LogK)) = q11EdgeS003G028082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G028082P04LogY_exact : logCoordinate q11EdgeS003G028082P04LogDown = q11EdgeS003G028082P04LogY := by
  have hBridge1 : q11EdgeS003G028082P04LogDown = N3.frac (2842420807) (2147483648) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2842420807 : Int) * 1 - (1 : Int) * 2147483648) * (2147483648 : Int) = (694937159 : Int) * 2147483648 * 1 := rfl
  have hBridge7 : (q11EdgeS003G028082P04LogDown - (1 : Rat)) = N3.frac (694937159) (2147483648) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((2842420807 : Int) * 1 + (1 : Int) * 2147483648) * (2147483648 : Int) = (4989904455 : Int) * 2147483648 * 1 := rfl
  have hBridge13 : (q11EdgeS003G028082P04LogDown + (1 : Rat)) = N3.frac (4989904455) (2147483648) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (694937159 : Int) * 2147483648 * (4989904455 : Int) = (694937159 : Int) * 2147483648 * (4989904455 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G028082P04LogDown - (1 : Rat)) / (q11EdgeS003G028082P04LogDown + (1 : Rat))) = N3.frac (694937159) (4989904455) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G028082P04LogDown = ((q11EdgeS003G028082P04LogDown - (1 : Rat)) / (q11EdgeS003G028082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G028082P04LogDown = N3.frac (694937159) (4989904455) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G028082P04LogY = N3.frac (694937159) (4989904455) := rfl
  have hInt23 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (694937159 : Int) * 4989904455 = (694937159 : Int) * 4989904455 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G028082P04LogDown = q11EdgeS003G028082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G028082P04LogH0 : Rat := ((35320385627942779581071353701847254176210561601924364312530156910433512235984233863390097479453292 : Rat) / 35090837237250733728500200905631708523456321363822932185185410067058694643684877170009659541015625)
def q11EdgeS003G028082P04LogH1 : Rat := ((475316820577053546388240533754474940885252602522238740248158995025079033842707 : Rat) / 1409318880849576329734782316656995070666699809593695407066319630988084522265625)
def q11EdgeS003G028082P04LogH2 : Rat := ((11479453376507148017764758966030869288003692985238597880672 : Rat) / 56601092031245983373579056784168869194019824994420131515625)
def q11EdgeS003G028082P04LogH3 : Rat := ((2308051112519502379356985363824136177309 : Rat) / 15912499036689383166535890615038517999375)
def q11EdgeS003G028082P04LogH4 : Rat := ((10305075928331416252 : Rat) / 91296870390105772425)
def q11EdgeS003G028082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082P04LogP1 : Rat := ((482937654958991281 : Rat) / 24899146470028847025)
def q11EdgeS003G028082P04LogP2 : Rat := ((233228778577289715824853825034020961 : Rat) / 619967494935949993501398335650851350625)
def q11EdgeS003G028082P04LogP3 : Rat := ((112634959395066118172682003241859094399291123970241041 : Rat) / 15436661463067086374612470032046055234732679543932763140625)
def q11EdgeS003G028082P04LogP4 : Rat := ((54395663156654434280859255279761519142314800432687494623209075787363521 : Rat) / 384359694777157180836758813633725928363645402616462383745359899360386687890625)
def q11EdgeS003G028082P04LogP5 : Rat := ((26269714004813893671739885454326672735510114467234775340672539753649425597069560616460401 : Rat) / 9570228337432018289590963883354102324578996735588072414141475472834189448277693773638998056640625)
def q11EdgeS003G028082P04LogP6 : Rat := ((12686634077928193201415622438400873731151020053172441131631556862547961836172009957172107624525763640763681 : Rat) / 238290517125340479676349895987514076429977133678668965057981524614643538592896521187513640355570786545258613525390625)
theorem q11EdgeS003G028082P04LogH6_exact : hsum (q11EdgeS003G028082P04LogY ^ 2) 6 0 = q11EdgeS003G028082P04LogH6 := by
  have hBridge1 : q11EdgeS003G028082P04LogY = N3.frac (694937159) (4989904455) := rfl
  have hInt2 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (694937159 : Int) * (694937159 : Int) * (24899146470028847025 : Int) = (482937654958991281 : Int) * 4989904455 * 4989904455 := rfl
  have hBridge6 : (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogY) = N3.frac (482937654958991281) (24899146470028847025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P04LogY ^ 2) = (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogY) := pow_two q11EdgeS003G028082P04LogY
  have hBridge8 : (q11EdgeS003G028082P04LogY ^ 2) = N3.frac (482937654958991281) (24899146470028847025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G028082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G028082P04LogH5_exact : hsum (q11EdgeS003G028082P04LogY ^ 2) 5 1 = q11EdgeS003G028082P04LogH5 := by
  have hBridge1 : q11EdgeS003G028082P04LogY = N3.frac (694937159) (4989904455) := rfl
  have hInt2 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (694937159 : Int) * (694937159 : Int) * (24899146470028847025 : Int) = (482937654958991281 : Int) * 4989904455 * 4989904455 := rfl
  have hBridge6 : (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogY) = N3.frac (482937654958991281) (24899146470028847025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P04LogY ^ 2) = (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogY) := pow_two q11EdgeS003G028082P04LogY
  have hBridge8 : (q11EdgeS003G028082P04LogY ^ 2) = N3.frac (482937654958991281) (24899146470028847025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (482937654958991281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24899146470028847025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G028082P04LogY ^ 2) * q11EdgeS003G028082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082P04LogY ^ 2) * q11EdgeS003G028082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082P04LogY ^ 2) * q11EdgeS003G028082P04LogH6)) = q11EdgeS003G028082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P04LogY ^ 2) 5 0 q11EdgeS003G028082P04LogH6 q11EdgeS003G028082P04LogH5 q11EdgeS003G028082P04LogH6_exact hBridge32
theorem q11EdgeS003G028082P04LogH4_exact : hsum (q11EdgeS003G028082P04LogY ^ 2) 4 2 = q11EdgeS003G028082P04LogH4 := by
  have hBridge1 : q11EdgeS003G028082P04LogY = N3.frac (694937159) (4989904455) := rfl
  have hInt2 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (694937159 : Int) * (694937159 : Int) * (24899146470028847025 : Int) = (482937654958991281 : Int) * 4989904455 * 4989904455 := rfl
  have hBridge6 : (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogY) = N3.frac (482937654958991281) (24899146470028847025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P04LogY ^ 2) = (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogY) := pow_two q11EdgeS003G028082P04LogY
  have hBridge8 : (q11EdgeS003G028082P04LogY ^ 2) = N3.frac (482937654958991281) (24899146470028847025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P04LogH4 = N3.frac (10305075928331416252) (91296870390105772425) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (273890611170317317275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (482937654958991281 : Int) * (1 : Int) * (273890611170317317275 : Int) = (482937654958991281 : Int) * 24899146470028847025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G028082P04LogY ^ 2) * q11EdgeS003G028082P04LogH5) = N3.frac (482937654958991281) (273890611170317317275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (273890611170317317275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91296870390105772425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 273890611170317317275 + (482937654958991281 : Int) * 9) * (91296870390105772425 : Int) = (10305075928331416252 : Int) * 9 * 273890611170317317275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082P04LogY ^ 2) * q11EdgeS003G028082P04LogH5)) = N3.frac (10305075928331416252) (91296870390105772425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91296870390105772425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91296870390105772425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10305075928331416252 : Int) * 91296870390105772425 = (10305075928331416252 : Int) * 91296870390105772425 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082P04LogY ^ 2) * q11EdgeS003G028082P04LogH5)) = q11EdgeS003G028082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P04LogY ^ 2) 4 1 q11EdgeS003G028082P04LogH5 q11EdgeS003G028082P04LogH4 q11EdgeS003G028082P04LogH5_exact hBridge32
theorem q11EdgeS003G028082P04LogH3_exact : hsum (q11EdgeS003G028082P04LogY ^ 2) 3 3 = q11EdgeS003G028082P04LogH3 := by
  have hBridge1 : q11EdgeS003G028082P04LogY = N3.frac (694937159) (4989904455) := rfl
  have hInt2 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (694937159 : Int) * (694937159 : Int) * (24899146470028847025 : Int) = (482937654958991281 : Int) * 4989904455 * 4989904455 := rfl
  have hBridge6 : (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogY) = N3.frac (482937654958991281) (24899146470028847025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P04LogY ^ 2) = (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogY) := pow_two q11EdgeS003G028082P04LogY
  have hBridge8 : (q11EdgeS003G028082P04LogY ^ 2) = N3.frac (482937654958991281) (24899146470028847025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P04LogH3 = N3.frac (2308051112519502379356985363824136177309) (15912499036689383166535890615038517999375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P04LogH4 = N3.frac (10305075928331416252) (91296870390105772425) := rfl
  have hInt19 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91296870390105772425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2273214148098483309505127230719788285625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (482937654958991281 : Int) * (10305075928331416252 : Int) * (2273214148098483309505127230719788285625 : Int) = (4976709203002724264551161872049698812 : Int) * 24899146470028847025 * 91296870390105772425 := rfl
  have hBridge23 : ((q11EdgeS003G028082P04LogY ^ 2) * q11EdgeS003G028082P04LogH4) = N3.frac (4976709203002724264551161872049698812) (2273214148098483309505127230719788285625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2273214148098483309505127230719788285625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15912499036689383166535890615038517999375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2273214148098483309505127230719788285625 + (4976709203002724264551161872049698812 : Int) * 7) * (15912499036689383166535890615038517999375 : Int) = (2308051112519502379356985363824136177309 : Int) * 7 * 2273214148098483309505127230719788285625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082P04LogY ^ 2) * q11EdgeS003G028082P04LogH4)) = N3.frac (2308051112519502379356985363824136177309) (15912499036689383166535890615038517999375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15912499036689383166535890615038517999375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15912499036689383166535890615038517999375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2308051112519502379356985363824136177309 : Int) * 15912499036689383166535890615038517999375 = (2308051112519502379356985363824136177309 : Int) * 15912499036689383166535890615038517999375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082P04LogY ^ 2) * q11EdgeS003G028082P04LogH4)) = q11EdgeS003G028082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P04LogY ^ 2) 3 2 q11EdgeS003G028082P04LogH4 q11EdgeS003G028082P04LogH3 q11EdgeS003G028082P04LogH4_exact hBridge32
theorem q11EdgeS003G028082P04LogH2_exact : hsum (q11EdgeS003G028082P04LogY ^ 2) 2 4 = q11EdgeS003G028082P04LogH2 := by
  have hBridge1 : q11EdgeS003G028082P04LogY = N3.frac (694937159) (4989904455) := rfl
  have hInt2 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (694937159 : Int) * (694937159 : Int) * (24899146470028847025 : Int) = (482937654958991281 : Int) * 4989904455 * 4989904455 := rfl
  have hBridge6 : (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogY) = N3.frac (482937654958991281) (24899146470028847025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P04LogY ^ 2) = (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogY) := pow_two q11EdgeS003G028082P04LogY
  have hBridge8 : (q11EdgeS003G028082P04LogY ^ 2) = N3.frac (482937654958991281) (24899146470028847025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P04LogH2 = N3.frac (11479453376507148017764758966030869288003692985238597880672) (56601092031245983373579056784168869194019824994420131515625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P04LogH3 = N3.frac (2308051112519502379356985363824136177309) (15912499036689383166535890615038517999375) := rfl
  have hInt19 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15912499036689383166535890615038517999375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56601092031245983373579056784168869194019824994420131515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (482937654958991281 : Int) * (2308051112519502379356985363824136177309 : Int) * (56601092031245983373579056784168869194019824994420131515625 : Int) = (159234970257951343048947609197095449199727986354571577547 : Int) * 24899146470028847025 * 15912499036689383166535890615038517999375 := rfl
  have hBridge23 : ((q11EdgeS003G028082P04LogY ^ 2) * q11EdgeS003G028082P04LogH3) = N3.frac (159234970257951343048947609197095449199727986354571577547) (56601092031245983373579056784168869194019824994420131515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56601092031245983373579056784168869194019824994420131515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56601092031245983373579056784168869194019824994420131515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56601092031245983373579056784168869194019824994420131515625 + (159234970257951343048947609197095449199727986354571577547 : Int) * 5) * (56601092031245983373579056784168869194019824994420131515625 : Int) = (11479453376507148017764758966030869288003692985238597880672 : Int) * 5 * 56601092031245983373579056784168869194019824994420131515625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082P04LogY ^ 2) * q11EdgeS003G028082P04LogH3)) = N3.frac (11479453376507148017764758966030869288003692985238597880672) (56601092031245983373579056784168869194019824994420131515625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56601092031245983373579056784168869194019824994420131515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56601092031245983373579056784168869194019824994420131515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11479453376507148017764758966030869288003692985238597880672 : Int) * 56601092031245983373579056784168869194019824994420131515625 = (11479453376507148017764758966030869288003692985238597880672 : Int) * 56601092031245983373579056784168869194019824994420131515625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082P04LogY ^ 2) * q11EdgeS003G028082P04LogH3)) = q11EdgeS003G028082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P04LogY ^ 2) 2 3 q11EdgeS003G028082P04LogH3 q11EdgeS003G028082P04LogH2 q11EdgeS003G028082P04LogH3_exact hBridge32
theorem q11EdgeS003G028082P04LogH1_exact : hsum (q11EdgeS003G028082P04LogY ^ 2) 1 5 = q11EdgeS003G028082P04LogH1 := by
  have hBridge1 : q11EdgeS003G028082P04LogY = N3.frac (694937159) (4989904455) := rfl
  have hInt2 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (694937159 : Int) * (694937159 : Int) * (24899146470028847025 : Int) = (482937654958991281 : Int) * 4989904455 * 4989904455 := rfl
  have hBridge6 : (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogY) = N3.frac (482937654958991281) (24899146470028847025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P04LogY ^ 2) = (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogY) := pow_two q11EdgeS003G028082P04LogY
  have hBridge8 : (q11EdgeS003G028082P04LogY ^ 2) = N3.frac (482937654958991281) (24899146470028847025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P04LogH1 = N3.frac (475316820577053546388240533754474940885252602522238740248158995025079033842707) (1409318880849576329734782316656995070666699809593695407066319630988084522265625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P04LogH2 = N3.frac (11479453376507148017764758966030869288003692985238597880672) (56601092031245983373579056784168869194019824994420131515625) := rfl
  have hInt19 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56601092031245983373579056784168869194019824994420131515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1409318880849576329734782316656995070666699809593695407066319630988084522265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (482937654958991281 : Int) * (11479453376507148017764758966030869288003692985238597880672 : Int) * (1409318880849576329734782316656995070666699809593695407066319630988084522265625 : Int) = (5543860293861436476646428202143250663019332657673604559385784695717526420832 : Int) * 24899146470028847025 * 56601092031245983373579056784168869194019824994420131515625 := rfl
  have hBridge23 : ((q11EdgeS003G028082P04LogY ^ 2) * q11EdgeS003G028082P04LogH2) = N3.frac (5543860293861436476646428202143250663019332657673604559385784695717526420832) (1409318880849576329734782316656995070666699809593695407066319630988084522265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1409318880849576329734782316656995070666699809593695407066319630988084522265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1409318880849576329734782316656995070666699809593695407066319630988084522265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1409318880849576329734782316656995070666699809593695407066319630988084522265625 + (5543860293861436476646428202143250663019332657673604559385784695717526420832 : Int) * 3) * (1409318880849576329734782316656995070666699809593695407066319630988084522265625 : Int) = (475316820577053546388240533754474940885252602522238740248158995025079033842707 : Int) * 3 * 1409318880849576329734782316656995070666699809593695407066319630988084522265625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082P04LogY ^ 2) * q11EdgeS003G028082P04LogH2)) = N3.frac (475316820577053546388240533754474940885252602522238740248158995025079033842707) (1409318880849576329734782316656995070666699809593695407066319630988084522265625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1409318880849576329734782316656995070666699809593695407066319630988084522265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1409318880849576329734782316656995070666699809593695407066319630988084522265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (475316820577053546388240533754474940885252602522238740248158995025079033842707 : Int) * 1409318880849576329734782316656995070666699809593695407066319630988084522265625 = (475316820577053546388240533754474940885252602522238740248158995025079033842707 : Int) * 1409318880849576329734782316656995070666699809593695407066319630988084522265625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082P04LogY ^ 2) * q11EdgeS003G028082P04LogH2)) = q11EdgeS003G028082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P04LogY ^ 2) 1 4 q11EdgeS003G028082P04LogH2 q11EdgeS003G028082P04LogH1 q11EdgeS003G028082P04LogH2_exact hBridge32
theorem q11EdgeS003G028082P04LogH0_exact : hsum (q11EdgeS003G028082P04LogY ^ 2) 0 6 = q11EdgeS003G028082P04LogH0 := by
  have hBridge1 : q11EdgeS003G028082P04LogY = N3.frac (694937159) (4989904455) := rfl
  have hInt2 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (694937159 : Int) * (694937159 : Int) * (24899146470028847025 : Int) = (482937654958991281 : Int) * 4989904455 * 4989904455 := rfl
  have hBridge6 : (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogY) = N3.frac (482937654958991281) (24899146470028847025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P04LogY ^ 2) = (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogY) := pow_two q11EdgeS003G028082P04LogY
  have hBridge8 : (q11EdgeS003G028082P04LogY ^ 2) = N3.frac (482937654958991281) (24899146470028847025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P04LogH0 = N3.frac (35320385627942779581071353701847254176210561601924364312530156910433512235984233863390097479453292) (35090837237250733728500200905631708523456321363822932185185410067058694643684877170009659541015625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P04LogH1 = N3.frac (475316820577053546388240533754474940885252602522238740248158995025079033842707) (1409318880849576329734782316656995070666699809593695407066319630988084522265625) := rfl
  have hInt19 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1409318880849576329734782316656995070666699809593695407066319630988084522265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35090837237250733728500200905631708523456321363822932185185410067058694643684877170009659541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (482937654958991281 : Int) * (475316820577053546388240533754474940885252602522238740248158995025079033842707 : Int) * (35090837237250733728500200905631708523456321363822932185185410067058694643684877170009659541015625 : Int) = (229548390692045852571152796215545652754240238101432127344746843374817592299356693380437938437667 : Int) * 24899146470028847025 * 1409318880849576329734782316656995070666699809593695407066319630988084522265625 := rfl
  have hBridge23 : ((q11EdgeS003G028082P04LogY ^ 2) * q11EdgeS003G028082P04LogH1) = N3.frac (229548390692045852571152796215545652754240238101432127344746843374817592299356693380437938437667) (35090837237250733728500200905631708523456321363822932185185410067058694643684877170009659541015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35090837237250733728500200905631708523456321363822932185185410067058694643684877170009659541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35090837237250733728500200905631708523456321363822932185185410067058694643684877170009659541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35090837237250733728500200905631708523456321363822932185185410067058694643684877170009659541015625 + (229548390692045852571152796215545652754240238101432127344746843374817592299356693380437938437667 : Int) * 1) * (35090837237250733728500200905631708523456321363822932185185410067058694643684877170009659541015625 : Int) = (35320385627942779581071353701847254176210561601924364312530156910433512235984233863390097479453292 : Int) * 1 * 35090837237250733728500200905631708523456321363822932185185410067058694643684877170009659541015625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082P04LogY ^ 2) * q11EdgeS003G028082P04LogH1)) = N3.frac (35320385627942779581071353701847254176210561601924364312530156910433512235984233863390097479453292) (35090837237250733728500200905631708523456321363822932185185410067058694643684877170009659541015625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35090837237250733728500200905631708523456321363822932185185410067058694643684877170009659541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35090837237250733728500200905631708523456321363822932185185410067058694643684877170009659541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35320385627942779581071353701847254176210561601924364312530156910433512235984233863390097479453292 : Int) * 35090837237250733728500200905631708523456321363822932185185410067058694643684877170009659541015625 = (35320385627942779581071353701847254176210561601924364312530156910433512235984233863390097479453292 : Int) * 35090837237250733728500200905631708523456321363822932185185410067058694643684877170009659541015625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082P04LogY ^ 2) * q11EdgeS003G028082P04LogH1)) = q11EdgeS003G028082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P04LogY ^ 2) 0 5 q11EdgeS003G028082P04LogH1 q11EdgeS003G028082P04LogH0 q11EdgeS003G028082P04LogH1_exact hBridge32
theorem q11EdgeS003G028082P04LogP0_exact : (q11EdgeS003G028082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G028082P04LogP0 := by
  have hBridge1 : q11EdgeS003G028082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G028082P04LogP1_exact : (q11EdgeS003G028082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G028082P04LogP1 := by
  have hBridge1 : q11EdgeS003G028082P04LogP1 = N3.frac (482937654958991281) (24899146470028847025) := rfl
  have hBridge2 : q11EdgeS003G028082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082P04LogY = N3.frac (694937159) (4989904455) := rfl
  have hInt4 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (694937159 : Int) * (694937159 : Int) * (24899146470028847025 : Int) = (482937654958991281 : Int) * 4989904455 * 4989904455 := rfl
  have hBridge8 : (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogY) = N3.frac (482937654958991281) (24899146470028847025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P04LogY ^ 2) = (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogY) := pow_two q11EdgeS003G028082P04LogY
  have hBridge10 : (q11EdgeS003G028082P04LogY ^ 2) = N3.frac (482937654958991281) (24899146470028847025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (482937654958991281 : Int) * (24899146470028847025 : Int) = (482937654958991281 : Int) * 1 * 24899146470028847025 := rfl
  have hBridge15 : (q11EdgeS003G028082P04LogP0 * (q11EdgeS003G028082P04LogY ^ 2)) = N3.frac (482937654958991281) (24899146470028847025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (482937654958991281 : Int) * 24899146470028847025 = (482937654958991281 : Int) * 24899146470028847025 := rfl
  have hBridge19 : (q11EdgeS003G028082P04LogP0 * (q11EdgeS003G028082P04LogY ^ 2)) = q11EdgeS003G028082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P04LogY ^ 2) 0 q11EdgeS003G028082P04LogP0 q11EdgeS003G028082P04LogP1 q11EdgeS003G028082P04LogP0_exact hBridge19
theorem q11EdgeS003G028082P04LogP2_exact : (q11EdgeS003G028082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G028082P04LogP2 := by
  have hBridge1 : q11EdgeS003G028082P04LogP2 = N3.frac (233228778577289715824853825034020961) (619967494935949993501398335650851350625) := rfl
  have hBridge2 : q11EdgeS003G028082P04LogP1 = N3.frac (482937654958991281) (24899146470028847025) := rfl
  have hBridge3 : q11EdgeS003G028082P04LogY = N3.frac (694937159) (4989904455) := rfl
  have hInt4 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (694937159 : Int) * (694937159 : Int) * (24899146470028847025 : Int) = (482937654958991281 : Int) * 4989904455 * 4989904455 := rfl
  have hBridge8 : (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogY) = N3.frac (482937654958991281) (24899146470028847025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P04LogY ^ 2) = (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogY) := pow_two q11EdgeS003G028082P04LogY
  have hBridge10 : (q11EdgeS003G028082P04LogY ^ 2) = N3.frac (482937654958991281) (24899146470028847025) := hBridge9.trans hBridge8
  have hInt11 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (619967494935949993501398335650851350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (482937654958991281 : Int) * (482937654958991281 : Int) * (619967494935949993501398335650851350625 : Int) = (233228778577289715824853825034020961 : Int) * 24899146470028847025 * 24899146470028847025 := rfl
  have hBridge15 : (q11EdgeS003G028082P04LogP1 * (q11EdgeS003G028082P04LogY ^ 2)) = N3.frac (233228778577289715824853825034020961) (619967494935949993501398335650851350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (619967494935949993501398335650851350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (619967494935949993501398335650851350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (233228778577289715824853825034020961 : Int) * 619967494935949993501398335650851350625 = (233228778577289715824853825034020961 : Int) * 619967494935949993501398335650851350625 := rfl
  have hBridge19 : (q11EdgeS003G028082P04LogP1 * (q11EdgeS003G028082P04LogY ^ 2)) = q11EdgeS003G028082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P04LogY ^ 2) 1 q11EdgeS003G028082P04LogP1 q11EdgeS003G028082P04LogP2 q11EdgeS003G028082P04LogP1_exact hBridge19
theorem q11EdgeS003G028082P04LogP3_exact : (q11EdgeS003G028082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G028082P04LogP3 := by
  have hBridge1 : q11EdgeS003G028082P04LogP3 = N3.frac (112634959395066118172682003241859094399291123970241041) (15436661463067086374612470032046055234732679543932763140625) := rfl
  have hBridge2 : q11EdgeS003G028082P04LogP2 = N3.frac (233228778577289715824853825034020961) (619967494935949993501398335650851350625) := rfl
  have hBridge3 : q11EdgeS003G028082P04LogY = N3.frac (694937159) (4989904455) := rfl
  have hInt4 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (694937159 : Int) * (694937159 : Int) * (24899146470028847025 : Int) = (482937654958991281 : Int) * 4989904455 * 4989904455 := rfl
  have hBridge8 : (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogY) = N3.frac (482937654958991281) (24899146470028847025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P04LogY ^ 2) = (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogY) := pow_two q11EdgeS003G028082P04LogY
  have hBridge10 : (q11EdgeS003G028082P04LogY ^ 2) = N3.frac (482937654958991281) (24899146470028847025) := hBridge9.trans hBridge8
  have hInt11 : (619967494935949993501398335650851350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15436661463067086374612470032046055234732679543932763140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (233228778577289715824853825034020961 : Int) * (482937654958991281 : Int) * (15436661463067086374612470032046055234732679543932763140625 : Int) = (112634959395066118172682003241859094399291123970241041 : Int) * 619967494935949993501398335650851350625 * 24899146470028847025 := rfl
  have hBridge15 : (q11EdgeS003G028082P04LogP2 * (q11EdgeS003G028082P04LogY ^ 2)) = N3.frac (112634959395066118172682003241859094399291123970241041) (15436661463067086374612470032046055234732679543932763140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15436661463067086374612470032046055234732679543932763140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15436661463067086374612470032046055234732679543932763140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (112634959395066118172682003241859094399291123970241041 : Int) * 15436661463067086374612470032046055234732679543932763140625 = (112634959395066118172682003241859094399291123970241041 : Int) * 15436661463067086374612470032046055234732679543932763140625 := rfl
  have hBridge19 : (q11EdgeS003G028082P04LogP2 * (q11EdgeS003G028082P04LogY ^ 2)) = q11EdgeS003G028082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P04LogY ^ 2) 2 q11EdgeS003G028082P04LogP2 q11EdgeS003G028082P04LogP3 q11EdgeS003G028082P04LogP2_exact hBridge19
theorem q11EdgeS003G028082P04LogP4_exact : (q11EdgeS003G028082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G028082P04LogP4 := by
  have hBridge1 : q11EdgeS003G028082P04LogP4 = N3.frac (54395663156654434280859255279761519142314800432687494623209075787363521) (384359694777157180836758813633725928363645402616462383745359899360386687890625) := rfl
  have hBridge2 : q11EdgeS003G028082P04LogP3 = N3.frac (112634959395066118172682003241859094399291123970241041) (15436661463067086374612470032046055234732679543932763140625) := rfl
  have hBridge3 : q11EdgeS003G028082P04LogY = N3.frac (694937159) (4989904455) := rfl
  have hInt4 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (694937159 : Int) * (694937159 : Int) * (24899146470028847025 : Int) = (482937654958991281 : Int) * 4989904455 * 4989904455 := rfl
  have hBridge8 : (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogY) = N3.frac (482937654958991281) (24899146470028847025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P04LogY ^ 2) = (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogY) := pow_two q11EdgeS003G028082P04LogY
  have hBridge10 : (q11EdgeS003G028082P04LogY ^ 2) = N3.frac (482937654958991281) (24899146470028847025) := hBridge9.trans hBridge8
  have hInt11 : (15436661463067086374612470032046055234732679543932763140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (384359694777157180836758813633725928363645402616462383745359899360386687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (112634959395066118172682003241859094399291123970241041 : Int) * (482937654958991281 : Int) * (384359694777157180836758813633725928363645402616462383745359899360386687890625 : Int) = (54395663156654434280859255279761519142314800432687494623209075787363521 : Int) * 15436661463067086374612470032046055234732679543932763140625 * 24899146470028847025 := rfl
  have hBridge15 : (q11EdgeS003G028082P04LogP3 * (q11EdgeS003G028082P04LogY ^ 2)) = N3.frac (54395663156654434280859255279761519142314800432687494623209075787363521) (384359694777157180836758813633725928363645402616462383745359899360386687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (384359694777157180836758813633725928363645402616462383745359899360386687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (384359694777157180836758813633725928363645402616462383745359899360386687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54395663156654434280859255279761519142314800432687494623209075787363521 : Int) * 384359694777157180836758813633725928363645402616462383745359899360386687890625 = (54395663156654434280859255279761519142314800432687494623209075787363521 : Int) * 384359694777157180836758813633725928363645402616462383745359899360386687890625 := rfl
  have hBridge19 : (q11EdgeS003G028082P04LogP3 * (q11EdgeS003G028082P04LogY ^ 2)) = q11EdgeS003G028082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P04LogY ^ 2) 3 q11EdgeS003G028082P04LogP3 q11EdgeS003G028082P04LogP4 q11EdgeS003G028082P04LogP3_exact hBridge19
theorem q11EdgeS003G028082P04LogP5_exact : (q11EdgeS003G028082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G028082P04LogP5 := by
  have hBridge1 : q11EdgeS003G028082P04LogP5 = N3.frac (26269714004813893671739885454326672735510114467234775340672539753649425597069560616460401) (9570228337432018289590963883354102324578996735588072414141475472834189448277693773638998056640625) := rfl
  have hBridge2 : q11EdgeS003G028082P04LogP4 = N3.frac (54395663156654434280859255279761519142314800432687494623209075787363521) (384359694777157180836758813633725928363645402616462383745359899360386687890625) := rfl
  have hBridge3 : q11EdgeS003G028082P04LogY = N3.frac (694937159) (4989904455) := rfl
  have hInt4 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (694937159 : Int) * (694937159 : Int) * (24899146470028847025 : Int) = (482937654958991281 : Int) * 4989904455 * 4989904455 := rfl
  have hBridge8 : (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogY) = N3.frac (482937654958991281) (24899146470028847025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P04LogY ^ 2) = (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogY) := pow_two q11EdgeS003G028082P04LogY
  have hBridge10 : (q11EdgeS003G028082P04LogY ^ 2) = N3.frac (482937654958991281) (24899146470028847025) := hBridge9.trans hBridge8
  have hInt11 : (384359694777157180836758813633725928363645402616462383745359899360386687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9570228337432018289590963883354102324578996735588072414141475472834189448277693773638998056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54395663156654434280859255279761519142314800432687494623209075787363521 : Int) * (482937654958991281 : Int) * (9570228337432018289590963883354102324578996735588072414141475472834189448277693773638998056640625 : Int) = (26269714004813893671739885454326672735510114467234775340672539753649425597069560616460401 : Int) * 384359694777157180836758813633725928363645402616462383745359899360386687890625 * 24899146470028847025 := rfl
  have hBridge15 : (q11EdgeS003G028082P04LogP4 * (q11EdgeS003G028082P04LogY ^ 2)) = N3.frac (26269714004813893671739885454326672735510114467234775340672539753649425597069560616460401) (9570228337432018289590963883354102324578996735588072414141475472834189448277693773638998056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9570228337432018289590963883354102324578996735588072414141475472834189448277693773638998056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9570228337432018289590963883354102324578996735588072414141475472834189448277693773638998056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26269714004813893671739885454326672735510114467234775340672539753649425597069560616460401 : Int) * 9570228337432018289590963883354102324578996735588072414141475472834189448277693773638998056640625 = (26269714004813893671739885454326672735510114467234775340672539753649425597069560616460401 : Int) * 9570228337432018289590963883354102324578996735588072414141475472834189448277693773638998056640625 := rfl
  have hBridge19 : (q11EdgeS003G028082P04LogP4 * (q11EdgeS003G028082P04LogY ^ 2)) = q11EdgeS003G028082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P04LogY ^ 2) 4 q11EdgeS003G028082P04LogP4 q11EdgeS003G028082P04LogP5 q11EdgeS003G028082P04LogP4_exact hBridge19
theorem q11EdgeS003G028082P04LogP6_exact : (q11EdgeS003G028082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G028082P04LogP6 := by
  have hBridge1 : q11EdgeS003G028082P04LogP6 = N3.frac (12686634077928193201415622438400873731151020053172441131631556862547961836172009957172107624525763640763681) (238290517125340479676349895987514076429977133678668965057981524614643538592896521187513640355570786545258613525390625) := rfl
  have hBridge2 : q11EdgeS003G028082P04LogP5 = N3.frac (26269714004813893671739885454326672735510114467234775340672539753649425597069560616460401) (9570228337432018289590963883354102324578996735588072414141475472834189448277693773638998056640625) := rfl
  have hBridge3 : q11EdgeS003G028082P04LogY = N3.frac (694937159) (4989904455) := rfl
  have hInt4 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (694937159 : Int) * (694937159 : Int) * (24899146470028847025 : Int) = (482937654958991281 : Int) * 4989904455 * 4989904455 := rfl
  have hBridge8 : (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogY) = N3.frac (482937654958991281) (24899146470028847025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P04LogY ^ 2) = (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogY) := pow_two q11EdgeS003G028082P04LogY
  have hBridge10 : (q11EdgeS003G028082P04LogY ^ 2) = N3.frac (482937654958991281) (24899146470028847025) := hBridge9.trans hBridge8
  have hInt11 : (9570228337432018289590963883354102324578996735588072414141475472834189448277693773638998056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (238290517125340479676349895987514076429977133678668965057981524614643538592896521187513640355570786545258613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26269714004813893671739885454326672735510114467234775340672539753649425597069560616460401 : Int) * (482937654958991281 : Int) * (238290517125340479676349895987514076429977133678668965057981524614643538592896521187513640355570786545258613525390625 : Int) = (12686634077928193201415622438400873731151020053172441131631556862547961836172009957172107624525763640763681 : Int) * 9570228337432018289590963883354102324578996735588072414141475472834189448277693773638998056640625 * 24899146470028847025 := rfl
  have hBridge15 : (q11EdgeS003G028082P04LogP5 * (q11EdgeS003G028082P04LogY ^ 2)) = N3.frac (12686634077928193201415622438400873731151020053172441131631556862547961836172009957172107624525763640763681) (238290517125340479676349895987514076429977133678668965057981524614643538592896521187513640355570786545258613525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (238290517125340479676349895987514076429977133678668965057981524614643538592896521187513640355570786545258613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (238290517125340479676349895987514076429977133678668965057981524614643538592896521187513640355570786545258613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12686634077928193201415622438400873731151020053172441131631556862547961836172009957172107624525763640763681 : Int) * 238290517125340479676349895987514076429977133678668965057981524614643538592896521187513640355570786545258613525390625 = (12686634077928193201415622438400873731151020053172441131631556862547961836172009957172107624525763640763681 : Int) * 238290517125340479676349895987514076429977133678668965057981524614643538592896521187513640355570786545258613525390625 := rfl
  have hBridge19 : (q11EdgeS003G028082P04LogP5 * (q11EdgeS003G028082P04LogY ^ 2)) = q11EdgeS003G028082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P04LogY ^ 2) 5 q11EdgeS003G028082P04LogP5 q11EdgeS003G028082P04LogP6 q11EdgeS003G028082P04LogP5_exact hBridge19
def q11EdgeS003G028082P04LogPositive : QI := ⟨((1070381723119 : Rat) / 1099511627776), ((535190861577 : Rat) / 549755813888)⟩
theorem q11EdgeS003G028082P04LogPositive_exact : logPos q11EdgeS003G028082P04LogArgument q11EdgeS003G028082P04LogK = q11EdgeS003G028082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G028082P04LogArgument q11EdgeS003G028082P04LogK q11EdgeS003G028082P04LogDown q11EdgeS003G028082P04LogUp q11EdgeS003G028082P04LogY q11EdgeS003G028082P04LogH0 q11EdgeS003G028082P04LogP6 q11EdgeS003G028082P04LogPositive
    q11EdgeS003G028082P04LogDown_exact q11EdgeS003G028082P04LogUp_exact q11EdgeS003G028082P04LogY_exact q11EdgeS003G028082P04LogH0_exact q11EdgeS003G028082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P04LogDown = N3.frac (2842420807) (2147483648) := rfl
  have hBridge5 : q11EdgeS003G028082P04LogUp = N3.frac (1455319453185) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G028082P04LogY = N3.frac (694937159) (4989904455) := rfl
  have hBridge7 : q11EdgeS003G028082P04LogH0 = N3.frac (35320385627942779581071353701847254176210561601924364312530156910433512235984233863390097479453292) (35090837237250733728500200905631708523456321363822932185185410067058694643684877170009659541015625) := rfl
  have hBridge8 : q11EdgeS003G028082P04LogP6 = N3.frac (12686634077928193201415622438400873731151020053172441131631556862547961836172009957172107624525763640763681) (238290517125340479676349895987514076429977133678668965057981524614643538592896521187513640355570786545258613525390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (2147483648 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147483647 rfl
  have hInt11 : (0 : Int) * 2147483648 < (2842420807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2842420806 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G028082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (4989904455 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4989904454 rfl
  have hInt15 : (0 : Int) * 4989904455 ≤ (694937159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 694937159 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G028082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35090837237250733728500200905631708523456321363822932185185410067058694643684877170009659541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (175099925059837328183861912967406696950456169971251725142019562694618029149007806206758992536747122412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (694937159 : Int) * (35320385627942779581071353701847254176210561601924364312530156910433512235984233863390097479453292 : Int) * (175099925059837328183861912967406696950456169971251725142019562694618029149007806206758992536747122412109375 : Int) = (24545448443066986256632936717845863869166653065435806668230695345160882451666621049815908451104331615677428 : Int) * 4989904455 * 35090837237250733728500200905631708523456321363822932185185410067058694643684877170009659541015625 := rfl
  have hBridge21 : (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogH0) = N3.frac (24545448443066986256632936717845863869166653065435806668230695345160882451666621049815908451104331615677428) (175099925059837328183861912967406696950456169971251725142019562694618029149007806206758992536747122412109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (175099925059837328183861912967406696950456169971251725142019562694618029149007806206758992536747122412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (175099925059837328183861912967406696950456169971251725142019562694618029149007806206758992536747122412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (24545448443066986256632936717845863869166653065435806668230695345160882451666621049815908451104331615677428 : Int) * (175099925059837328183861912967406696950456169971251725142019562694618029149007806206758992536747122412109375 : Int) = (49090896886133972513265873435691727738333306130871613336461390690321764903333242099631816902208663231354856 : Int) * 1 * 175099925059837328183861912967406696950456169971251725142019562694618029149007806206758992536747122412109375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogH0)) = N3.frac (49090896886133972513265873435691727738333306130871613336461390690321764903333242099631816902208663231354856) (175099925059837328183861912967406696950456169971251725142019562694618029149007806206758992536747122412109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (238290517125340479676349895987514076429977133678668965057981524614643538592896521187513640355570786545258613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1189046912987990252928855304126883114353153394891320807213061342982301951461658782427576204383530451850040014757469935302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (694937159 : Int) * (12686634077928193201415622438400873731151020053172441131631556862547961836172009957172107624525763640763681 : Int) * (1189046912987990252928855304126883114353153394891320807213061342982301951461658782427576204383530451850040014757469935302734375 : Int) = (8816413443388003189394887435558955693843819675703685177110779160806034099669800034956896146630172906817809064522279 : Int) * 4989904455 * 238290517125340479676349895987514076429977133678668965057981524614643538592896521187513640355570786545258613525390625 := rfl
  have hBridge31 : (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogP6) = N3.frac (8816413443388003189394887435558955693843819675703685177110779160806034099669800034956896146630172906817809064522279) (1189046912987990252928855304126883114353153394891320807213061342982301951461658782427576204383530451850040014757469935302734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (4989904455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (694937159 : Int) * (694937159 : Int) * (24899146470028847025 : Int) = (482937654958991281 : Int) * 4989904455 * 4989904455 := rfl
  have hBridge36 : (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogY) = N3.frac (482937654958991281) (24899146470028847025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G028082P04LogY ^ 2) = (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogY) := pow_two q11EdgeS003G028082P04LogY
  have hBridge38 : (q11EdgeS003G028082P04LogY ^ 2) = N3.frac (482937654958991281) (24899146470028847025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 24899146470028847025 - (482937654958991281 : Int) * 1) * (24899146470028847025 : Int) = (24416208815069855744 : Int) * 1 * 24899146470028847025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G028082P04LogY ^ 2)) = N3.frac (24416208815069855744) (24899146470028847025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1189046912987990252928855304126883114353153394891320807213061342982301951461658782427576204383530451850040014757469935302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (24899146470028847025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1165984454662928539202251734877312921226008090387983085878891114937597406885595963717626796360170527886392882416844800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (24416208815069855744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (8816413443388003189394887435558955693843819675703685177110779160806034099669800034956896146630172906817809064522279 : Int) * 24899146470028847025 * (1165984454662928539202251734877312921226008090387983085878891114937597406885595963717626796360170527886392882416844800000000000 : Int) = (8816413443388003189394887435558955693843819675703685177110779160806034099669800034956896146630172906817809064522279 : Int) * 1189046912987990252928855304126883114353153394891320807213061342982301951461658782427576204383530451850040014757469935302734375 * (24416208815069855744 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogP6) / ((1 : Rat) - (q11EdgeS003G028082P04LogY ^ 2))) = N3.frac (8816413443388003189394887435558955693843819675703685177110779160806034099669800034956896146630172906817809064522279) (1165984454662928539202251734877312921226008090387983085878891114937597406885595963717626796360170527886392882416844800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1165984454662928539202251734877312921226008090387983085878891114937597406885595963717626796360170527886392882416844800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (582992227331464269601125867438656460613004045193991542939445557468798703442797981858813398180085263943196441208422400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (8816413443388003189394887435558955693843819675703685177110779160806034099669800034956896146630172906817809064522279 : Int) * (582992227331464269601125867438656460613004045193991542939445557468798703442797981858813398180085263943196441208422400000000000 : Int) = (8816413443388003189394887435558955693843819675703685177110779160806034099669800034956896146630172906817809064522279 : Int) * 1 * 1165984454662928539202251734877312921226008090387983085878891114937597406885595963717626796360170527886392882416844800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogP6) / ((1 : Rat) - (q11EdgeS003G028082P04LogY ^ 2)))) = N3.frac (8816413443388003189394887435558955693843819675703685177110779160806034099669800034956896146630172906817809064522279) (582992227331464269601125867438656460613004045193991542939445557468798703442797981858813398180085263943196441208422400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G028082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G028082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G028082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G028082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1455319453185 : Int) * 2147483648 - (2842420807 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 2147483648 := rfl
  have hBridge70 : (q11EdgeS003G028082P04LogUp - q11EdgeS003G028082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1455319453184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2842420807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 2147483648 * (1455319453184 : Int) = (1 : Int) * 1099511627776 * (2842420807 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G028082P04LogUp - q11EdgeS003G028082P04LogDown) / q11EdgeS003G028082P04LogDown) = N3.frac (1) (1455319453184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (175099925059837328183861912967406696950456169971251725142019562694618029149007806206758992536747122412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (582992227331464269601125867438656460613004045193991542939445557468798703442797981858813398180085263943196441208422400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6412914500646106965612384541825221066743044497133906972333901132156785737870777800446947379980937903375160853292646400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((49090896886133972513265873435691727738333306130871613336461390690321764903333242099631816902208663231354856 : Int) * 582992227331464269601125867438656460613004045193991542939445557468798703442797981858813398180085263943196441208422400000000000 - (8816413443388003189394887435558955693843819675703685177110779160806034099669800034956896146630172906817809064522279 : Int) * 175099925059837328183861912967406696950456169971251725142019562694618029149007806206758992536747122412109375) * (6412914500646106965612384541825221066743044497133906972333901132156785737870777800446947379980937903375160853292646400000000000 : Int) = (1797920383839383900235199107945856892037752133902449592965357412349219495520738368587044561328936730668890669335295166681094227 : Int) * 175099925059837328183861912967406696950456169971251725142019562694618029149007806206758992536747122412109375 * 582992227331464269601125867438656460613004045193991542939445557468798703442797981858813398180085263943196441208422400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogP6) / ((1 : Rat) - (q11EdgeS003G028082P04LogY ^ 2))))) = N3.frac (1797920383839383900235199107945856892037752133902449592965357412349219495520738368587044561328936730668890669335295166681094227) (6412914500646106965612384541825221066743044497133906972333901132156785737870777800446947379980937903375160853292646400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G028082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6412914500646106965612384541825221066743044497133906972333901132156785737870777800446947379980937903375160853292646400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (62626118170372138336058442791261924479912543917323310276698253243718610721394314457489720507626346712648055207936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1797920383839383900235199107945856892037752133902449592965357412349219495520738368587044561328936730668890669335295166681094227 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 6412914500646106965612384541825221066743044497133906972333901132156785737870777800446947379980937903375160853292646400000000000) * (62626118170372138336058442791261924479912543917323310276698253243718610721394314457489720507626346712648055207936000000000000000000000 : Int) = (60966933487638891755437801147108462582878871092355431177745934666094753668694386757047599683640946520752340260827679943431082604480187 : Int) * 6412914500646106965612384541825221066743044497133906972333901132156785737870777800446947379980937903375160853292646400000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogP6) / ((1 : Rat) - (q11EdgeS003G028082P04LogY ^ 2))))) + ((q11EdgeS003G028082P04LogK : Rat) * L2.lo)) = N3.frac (60966933487638891755437801147108462582878871092355431177745934666094753668694386757047599683640946520752340260827679943431082604480187) (62626118170372138336058442791261924479912543917323310276698253243718610721394314457489720507626346712648055207936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (175099925059837328183861912967406696950456169971251725142019562694618029149007806206758992536747122412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (582992227331464269601125867438656460613004045193991542939445557468798703442797981858813398180085263943196441208422400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1282582900129221393122476908365044213348608899426781394466780226431357147574155560089389475996187580675032170658529280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((49090896886133972513265873435691727738333306130871613336461390690321764903333242099631816902208663231354856 : Int) * 582992227331464269601125867438656460613004045193991542939445557468798703442797981858813398180085263943196441208422400000000000 + (8816413443388003189394887435558955693843819675703685177110779160806034099669800034956896146630172906817809064522279 : Int) * 175099925059837328183861912967406696950456169971251725142019562694618029149007806206758992536747122412109375) * (1282582900129221393122476908365044213348608899426781394466780226431357147574155560089389475996187580675032170658529280000000000 : Int) = (359584076806668999197947035622508883124009831833402725166167697249131327411694223755956032419597689178950894657057393220116873 : Int) * 175099925059837328183861912967406696950456169971251725142019562694618029149007806206758992536747122412109375 * 582992227331464269601125867438656460613004045193991542939445557468798703442797981858813398180085263943196441208422400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogP6) / ((1 : Rat) - (q11EdgeS003G028082P04LogY ^ 2))))) = N3.frac (359584076806668999197947035622508883124009831833402725166167697249131327411694223755956032419597689178950894657057393220116873) (1282582900129221393122476908365044213348608899426781394466780226431357147574155560089389475996187580675032170658529280000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1282582900129221393122476908365044213348608899426781394466780226431357147574155560089389475996187580675032170658529280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1455319453184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1282582900129221393122476908365044213348608899426781394466780226431357147574155560089389475996187580675032170658529280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((359584076806668999197947035622508883124009831833402725166167697249131327411694223755956032419597689178950894657057393220116873 : Int) * 1455319453184 + (1 : Int) * 1282582900129221393122476908365044213348608899426781394466780226431357147574155560089389475996187580675032170658529280000000000) * (1282582900129221393122476908365044213348608899426781394466780226431357147574155560089389475996187580675032170658529280000000000 : Int) = (359584076807550305977240846756449944832418046767778028504809818444055415275560168369714192464722770062270312980083313220116873 : Int) * 1282582900129221393122476908365044213348608899426781394466780226431357147574155560089389475996187580675032170658529280000000000 * 1455319453184 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogP6) / ((1 : Rat) - (q11EdgeS003G028082P04LogY ^ 2))))) + ((q11EdgeS003G028082P04LogUp - q11EdgeS003G028082P04LogDown) / q11EdgeS003G028082P04LogDown)) = N3.frac (359584076807550305977240846756449944832418046767778028504809818444055415275560168369714192464722770062270312980083313220116873) (1282582900129221393122476908365044213348608899426781394466780226431357147574155560089389475996187580675032170658529280000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G028082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1282582900129221393122476908365044213348608899426781394466780226431357147574155560089389475996187580675032170658529280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (62626118170372138336058442791261924479912543917323310276698253243718610721394314457489720507626346712648055207936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((359584076807550305977240846756449944832418046767778028504809818444055415275560168369714192464722770062270312980083313220116873 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1282582900129221393122476908365044213348608899426781394466780226431357147574155560089389475996187580675032170658529280000000000) * (62626118170372138336058442791261924479912543917323310276698253243718610721394314457489720507626346712648055207936000000000000000000000 : Int) = (60966933489576075638811024197274858472429168792338495344009945646252873667028335725735912054075984581718237164588444956349689038594373 : Int) * 1282582900129221393122476908365044213348608899426781394466780226431357147574155560089389475996187580675032170658529280000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogP6) / ((1 : Rat) - (q11EdgeS003G028082P04LogY ^ 2))))) + ((q11EdgeS003G028082P04LogUp - q11EdgeS003G028082P04LogDown) / q11EdgeS003G028082P04LogDown)) + ((q11EdgeS003G028082P04LogK : Rat) * L2.hi)) = N3.frac (60966933489576075638811024197274858472429168792338495344009945646252873667028335725735912054075984581718237164588444956349689038594373) (62626118170372138336058442791261924479912543917323310276698253243718610721394314457489720507626346712648055207936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (62626118170372138336058442791261924479912543917323310276698253243718610721394314457489720507626346712648055207936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1070381723119 : Int) * 62626118170372138336058442791261924479912543917323310276698253243718610721394314457489720507626346712648055207936000000000000000000000 ≤ (60966933487638891755437801147108462582878871092355431177745934666094753668694386757047599683640946520752340260827679943431082604480187 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47917603287209353180602968861100202345704236000416430255432036185079048657923455890879372470622919469285260167073232925927998710874112 rfl
  have hInt114 : (60966933487638891755437801147108462582878871092355431177745934666094753668694386757047599683640946520752340260827679943431082604480187 : Int) * 1099511627776 < ((1070381723119 : Int)+1) * 62626118170372138336058442791261924479912543917323310276698253243718610721394314457489720507626346712648055207936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14708514883162785155455473930161722134208307916906880021266217058639562063470858566610348037003427243362795040862767074072001289125887 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogP6) / ((1 : Rat) - (q11EdgeS003G028082P04LogY ^ 2))))) + ((q11EdgeS003G028082P04LogK : Rat) * L2.lo))) = N3.frac (1070381723119) 1099511627776 := root129_rdn_cert (1070381723119 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (62626118170372138336058442791261924479912543917323310276698253243718610721394314457489720507626346712648055207936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1070381723154 : Int)-1) * 62626118170372138336058442791261924479912543917323310276698253243718610721394314457489720507626346712648055207936000000000000000000000 < (60966933489576075638811024197274858472429168792338495344009945646252873667028335725735912054075984581718237164588444956349689038594373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48585790403682067374593566132878102762445511892622898208083183130744922735119554339614670888455162717048538534415861896323544224104447 rfl
  have hInt118 : (60966933489576075638811024197274858472429168792338495344009945646252873667028335725735912054075984581718237164588444956349689038594373 : Int) * 1099511627776 ≤ (1070381723154 : Int) * 62626118170372138336058442791261924479912543917323310276698253243718610721394314457489720507626346712648055207936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14040327766690070961464876658383821717467032024700412068615070112973687986274760117875049619171183995599516673520138103676455775895552 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogP6) / ((1 : Rat) - (q11EdgeS003G028082P04LogY ^ 2))))) + ((q11EdgeS003G028082P04LogUp - q11EdgeS003G028082P04LogDown) / q11EdgeS003G028082P04LogDown)) + ((q11EdgeS003G028082P04LogK : Rat) * L2.hi))) = N3.frac (1070381723154) 1099511627776 := root129_rup_cert (1070381723154 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G028082P04LogPositive.lo = N3.frac (1070381723119) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G028082P04LogPositive.hi = N3.frac (535190861577) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1070381723119 : Int) * 1099511627776 = (1070381723119 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogP6) / ((1 : Rat) - (q11EdgeS003G028082P04LogY ^ 2))))) + ((q11EdgeS003G028082P04LogK : Rat) * L2.lo))) = q11EdgeS003G028082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1070381723154 : Int) * 549755813888 = (535190861577 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082P04LogY * q11EdgeS003G028082P04LogP6) / ((1 : Rat) - (q11EdgeS003G028082P04LogY ^ 2))))) + ((q11EdgeS003G028082P04LogUp - q11EdgeS003G028082P04LogDown) / q11EdgeS003G028082P04LogDown)) + ((q11EdgeS003G028082P04LogK : Rat) * L2.hi))) = q11EdgeS003G028082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G028082P04LogValue : QI := ⟨((1070381723119 : Rat) / 1099511627776), ((535190861577 : Rat) / 549755813888)⟩
theorem q11EdgeS003G028082P04LogValue_exact : logI q11EdgeS003G028082P04LogArgument = q11EdgeS003G028082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G028082P04LogArgument q11EdgeS003G028082P04LogK q11EdgeS003G028082P04LogPositive q11EdgeS003G028082P04LogValue q11EdgeS003G028082P04LogK_exact q11EdgeS003G028082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P04LogArgument = N3.frac (112602278891172976282398228495576850783481) (42536198730805878937137606755112025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42536198730805878937137606755112025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42536198730805878937137606755112024999999 rfl
  have hInt7 : (0 : Int) * 42536198730805878937137606755112025000000 < (112602278891172976282398228495576850783481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112602278891172976282398228495576850783480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G028082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082P04LogPositive.lo = N3.frac (1070381723119) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G028082P04LogPositive.hi = N3.frac (535190861577) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G028082P04LogValue.lo = N3.frac (1070381723119) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G028082P04LogValue.hi = N3.frac (535190861577) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1070381723119 : Int) * 1099511627776 = (1070381723119 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G028082P04LogPositive.lo = q11EdgeS003G028082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (535190861577 : Int) * 549755813888 = (535190861577 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G028082P04LogPositive.hi = q11EdgeS003G028082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G028082P04AtanMagnitude : Rat := ((325659999717376383691 : Rat) / 80918746130000000000)
def q11EdgeS003G028082P04AtanReduced : Rat := ((80918746130000000000 : Rat) / 325659999717376383691)
def q11EdgeS003G028082P04AtanRatio : Rat := ((-1985015197376383691 : Rat) / 1383558744999505534764)
def q11EdgeS003G028082P04AtanDown : Rat := ((-1577487981 : Rat) / 1099511627776)
def q11EdgeS003G028082P04AtanUp : Rat := ((-394371995 : Rat) / 274877906944)
def q11EdgeS003G028082P04AtanIndex : Nat := 1
theorem q11EdgeS003G028082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G028082P04AtanArgument = q11EdgeS003G028082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G028082P04AtanArgument = N3.frac (325659999717376383691) (80918746130000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt5 : (0 : Int) * 80918746130000000000 ≤ (325659999717376383691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 325659999717376383691 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G028082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G028082P04AtanMagnitude = N3.frac (325659999717376383691) (80918746130000000000) := rfl
  have hInt8 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (325659999717376383691 : Int) * 80918746130000000000 = (325659999717376383691 : Int) * 80918746130000000000 := rfl
  have hBridge11 : q11EdgeS003G028082P04AtanArgument = q11EdgeS003G028082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G028082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G028082P04AtanMagnitude = q11EdgeS003G028082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G028082P04AtanMagnitude = N3.frac (325659999717376383691) (80918746130000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt5 : (1 : Int) * 80918746130000000000 < (325659999717376383691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 244741253587376383690 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G028082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (325659999717376383691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (325659999717376383691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 80918746130000000000 * (325659999717376383691 : Int) = (80918746130000000000 : Int) * 1 * (325659999717376383691 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G028082P04AtanMagnitude) = N3.frac (80918746130000000000) (325659999717376383691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G028082P04AtanReduced = N3.frac (80918746130000000000) (325659999717376383691) := rfl
  have hInt14 : (325659999717376383691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (325659999717376383691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (80918746130000000000 : Int) * 325659999717376383691 = (80918746130000000000 : Int) * 325659999717376383691 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G028082P04AtanMagnitude) = q11EdgeS003G028082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G028082P04AtanIndex_exact : atIdx q11EdgeS003G028082P04AtanReduced = q11EdgeS003G028082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G028082P04AtanReduced = N3.frac (80918746130000000000) (325659999717376383691) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (325659999717376383691 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 325659999717376383690 rfl
  have hInt12 : (1 : Int) * 325659999717376383691 ≤ (80918746130000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321689969322623616309 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G028082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (325659999717376383691 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 325659999717376383690 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (80918746130000000000 : Int) * 8 < (3 : Int) * 325659999717376383691 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 329630030112129151072 rfl
  have hBridge25 : q11EdgeS003G028082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G028082P04AtanIndex]
theorem q11EdgeS003G028082P04AtanRatio_exact : (q11EdgeS003G028082P04AtanReduced - (q11EdgeS003G028082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G028082P04AtanReduced * ((q11EdgeS003G028082P04AtanIndex : Rat) / 4)) = q11EdgeS003G028082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G028082P04AtanReduced = N3.frac (80918746130000000000) (325659999717376383691) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G028082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G028082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G028082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G028082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (325659999717376383691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1302639998869505534764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((80918746130000000000 : Int) * 4 - (1 : Int) * 325659999717376383691) * (1302639998869505534764 : Int) = (-1985015197376383691 : Int) * 325659999717376383691 * 4 := rfl
  have hBridge16 : (q11EdgeS003G028082P04AtanReduced - ((q11EdgeS003G028082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1985015197376383691) (1302639998869505534764) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (325659999717376383691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (325659999717376383691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80918746130000000000 : Int) * (1 : Int) * (325659999717376383691 : Int) = (20229686532500000000 : Int) * 325659999717376383691 * 4 := rfl
  have hBridge22 : (q11EdgeS003G028082P04AtanReduced * ((q11EdgeS003G028082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (20229686532500000000) (325659999717376383691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (325659999717376383691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (325659999717376383691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 325659999717376383691 + (20229686532500000000 : Int) * 1) * (325659999717376383691 : Int) = (345889686249876383691 : Int) * 1 * 325659999717376383691 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G028082P04AtanReduced * ((q11EdgeS003G028082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (345889686249876383691) (325659999717376383691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1302639998869505534764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (325659999717376383691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1383558744999505534764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (345889686249876383691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1985015197376383691 : Int) * 325659999717376383691 * (1383558744999505534764 : Int) = (-1985015197376383691 : Int) * 1302639998869505534764 * (345889686249876383691 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G028082P04AtanReduced - ((q11EdgeS003G028082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082P04AtanReduced * ((q11EdgeS003G028082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1985015197376383691) (1383558744999505534764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G028082P04AtanRatio = N3.frac (-1985015197376383691) (1383558744999505534764) := rfl
  have hInt35 : (1383558744999505534764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1383558744999505534764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1985015197376383691 : Int) * 1383558744999505534764 = (-1985015197376383691 : Int) * 1383558744999505534764 := rfl
  have hBridge38 : ((q11EdgeS003G028082P04AtanReduced - ((q11EdgeS003G028082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082P04AtanReduced * ((q11EdgeS003G028082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G028082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G028082P04AtanDown_exact : rdn q11EdgeS003G028082P04AtanRatio = q11EdgeS003G028082P04AtanDown := by
  have hBridge1 : q11EdgeS003G028082P04AtanRatio = N3.frac (-1985015197376383691) (1383558744999505534764) := rfl
  have hInt2 : 0 < (1383558744999505534764 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-1577487981 : Int) * 1383558744999505534764 ≤ (-1985015197376383691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 416758275401438670268 rfl
  have hInt4 : (-1985015197376383691 : Int) * 1099511627776 < ((-1577487981 : Int)+1) * 1383558744999505534764 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 966800469598066864495 rfl
  have hBridge5 : (rdn q11EdgeS003G028082P04AtanRatio) = N3.frac (-1577487981) 1099511627776 := root129_rdn_cert (-1577487981 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082P04AtanDown = N3.frac (-1577487981) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-1577487981 : Int) * 1099511627776 = (-1577487981 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G028082P04AtanRatio) = q11EdgeS003G028082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G028082P04AtanUp_exact : rup q11EdgeS003G028082P04AtanRatio = q11EdgeS003G028082P04AtanUp := by
  have hBridge1 : q11EdgeS003G028082P04AtanRatio = N3.frac (-1985015197376383691) (1383558744999505534764) := rfl
  have hInt2 : 0 < (1383558744999505534764 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-1577487980 : Int)-1) * 1383558744999505534764 < (-1985015197376383691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 416758275401438670267 rfl
  have hInt4 : (-1985015197376383691 : Int) * 1099511627776 ≤ (-1577487980 : Int) * 1383558744999505534764 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 966800469598066864496 rfl
  have hBridge5 : (rup q11EdgeS003G028082P04AtanRatio) = N3.frac (-1577487980) 1099511627776 := root129_rup_cert (-1577487980 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082P04AtanUp = N3.frac (-394371995) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-1577487980 : Int) * 274877906944 = (-394371995 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G028082P04AtanRatio) = q11EdgeS003G028082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G028082P04AtanH0 : Rat := ((994165520929503723685125296906221227269500374726392943944614102593602841887769596939069407444264669286185079759047899321157 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G028082P04AtanH1 : Rat := ((822353993183418764191691080427875286533478304990799574235735046674416416711695013568740692648952969 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G028082P04AtanH2 : Rat := ((136047023958726190862069410865728412421204809342121403711160500692996421877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G028082P04AtanH3 : Rat := ((16076492272375678678235628407050426053654038477175 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G028082P04AtanH4 : Rat := ((13298161619545949126660687 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G028082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082P04AtanP1 : Rat := ((2488468330199456361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G028082P04AtanP2 : Rat := ((6192474630405670575170877099943362321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G028082P04AtanP3 : Rat := ((15409777003328094734091147008219662029056730284651173881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G028082P04AtanP4 : Rat := ((38346742048217846389930897328053961467186743963671862985326706026682507041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G028082P04AtanP5 : Rat := ((95424653153317945307291087065536507464652812915295390409517468639763414916729373286754737801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G028082P04AtanP6 : Rat := ((237461227292299395385513960700849540278423199676676537821568571102976090773749463245061132312829051831296602161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G028082P04AtanH6_exact : hsum (-q11EdgeS003G028082P04AtanDown ^ 2) 6 0 = q11EdgeS003G028082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G028082P04AtanDown = N3.frac (-1577487981) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1577487981 : Int) * (-1577487981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2488468330199456361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanDown) = N3.frac (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P04AtanDown ^ 2) = (q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanDown) := pow_two q11EdgeS003G028082P04AtanDown
  have hBridge8 : (q11EdgeS003G028082P04AtanDown ^ 2) = N3.frac (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P04AtanDown ^ 2)) = N3.frac (-2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G028082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G028082P04AtanH5_exact : hsum (-q11EdgeS003G028082P04AtanDown ^ 2) 5 1 = q11EdgeS003G028082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G028082P04AtanDown = N3.frac (-1577487981) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1577487981 : Int) * (-1577487981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2488468330199456361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanDown) = N3.frac (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P04AtanDown ^ 2) = (q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanDown) := pow_two q11EdgeS003G028082P04AtanDown
  have hBridge8 : (q11EdgeS003G028082P04AtanDown ^ 2) = N3.frac (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P04AtanDown ^ 2)) = N3.frac (-2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2488468330199456361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P04AtanDown ^ 2)) * q11EdgeS003G028082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082P04AtanDown ^ 2)) * q11EdgeS003G028082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082P04AtanDown ^ 2)) * q11EdgeS003G028082P04AtanH6)) = q11EdgeS003G028082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P04AtanDown ^ 2) 5 0 q11EdgeS003G028082P04AtanH6 q11EdgeS003G028082P04AtanH5 q11EdgeS003G028082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e79a3d49a5fa9a9f : q11EdgeS003G028082P04AtanH4 = N3.frac (13298161619545949126660687) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G028082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P04AtanH4_exact : hsum (-q11EdgeS003G028082P04AtanDown ^ 2) 4 2 = q11EdgeS003G028082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G028082P04AtanDown = N3.frac (-1577487981) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1577487981 : Int) * (-1577487981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2488468330199456361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanDown) = N3.frac (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P04AtanDown ^ 2) = (q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanDown) := pow_two q11EdgeS003G028082P04AtanDown
  have hBridge8 : (q11EdgeS003G028082P04AtanDown ^ 2) = N3.frac (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P04AtanDown ^ 2)) = N3.frac (-2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P04AtanH4 = N3.frac (13298161619545949126660687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e79a3d49a5fa9a9f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2488468330199456361 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2488468330199456361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P04AtanDown ^ 2)) * q11EdgeS003G028082P04AtanH5) = N3.frac (-2488468330199456361) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2488468330199456361 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298161619545949126660687 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082P04AtanDown ^ 2)) * q11EdgeS003G028082P04AtanH5)) = N3.frac (13298161619545949126660687) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298161619545949126660687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298161619545949126660687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082P04AtanDown ^ 2)) * q11EdgeS003G028082P04AtanH5)) = q11EdgeS003G028082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P04AtanDown ^ 2) 4 1 q11EdgeS003G028082P04AtanH5 q11EdgeS003G028082P04AtanH4 q11EdgeS003G028082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_64c62c9dea6253ce : q11EdgeS003G028082P04AtanH3 = N3.frac (16076492272375678678235628407050426053654038477175) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G028082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P04AtanH3_exact : hsum (-q11EdgeS003G028082P04AtanDown ^ 2) 3 3 = q11EdgeS003G028082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G028082P04AtanDown = N3.frac (-1577487981) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1577487981 : Int) * (-1577487981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2488468330199456361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanDown) = N3.frac (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P04AtanDown ^ 2) = (q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanDown) := pow_two q11EdgeS003G028082P04AtanDown
  have hBridge8 : (q11EdgeS003G028082P04AtanDown ^ 2) = N3.frac (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P04AtanDown ^ 2)) = N3.frac (-2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P04AtanH3 = N3.frac (16076492272375678678235628407050426053654038477175) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_64c62c9dea6253ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P04AtanH4 = N3.frac (13298161619545949126660687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e79a3d49a5fa9a9f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2488468330199456361 : Int) * (13298161619545949126660687 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-3676894893346000700678975526737508745642223 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P04AtanDown ^ 2)) * q11EdgeS003G028082P04AtanH4) = N3.frac (-3676894893346000700678975526737508745642223) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-3676894893346000700678975526737508745642223 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076492272375678678235628407050426053654038477175 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082P04AtanDown ^ 2)) * q11EdgeS003G028082P04AtanH4)) = N3.frac (16076492272375678678235628407050426053654038477175) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076492272375678678235628407050426053654038477175 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076492272375678678235628407050426053654038477175 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082P04AtanDown ^ 2)) * q11EdgeS003G028082P04AtanH4)) = q11EdgeS003G028082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P04AtanDown ^ 2) 3 2 q11EdgeS003G028082P04AtanH4 q11EdgeS003G028082P04AtanH3 q11EdgeS003G028082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b3921d1db04b9a5c : q11EdgeS003G028082P04AtanH2 = N3.frac (136047023958726190862069410865728412421204809342121403711160500692996421877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G028082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P04AtanH2_exact : hsum (-q11EdgeS003G028082P04AtanDown ^ 2) 2 4 = q11EdgeS003G028082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G028082P04AtanDown = N3.frac (-1577487981) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1577487981 : Int) * (-1577487981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2488468330199456361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanDown) = N3.frac (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P04AtanDown ^ 2) = (q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanDown) := pow_two q11EdgeS003G028082P04AtanDown
  have hBridge8 : (q11EdgeS003G028082P04AtanDown ^ 2) = N3.frac (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P04AtanDown ^ 2)) = N3.frac (-2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P04AtanH2 = N3.frac (136047023958726190862069410865728412421204809342121403711160500692996421877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b3921d1db04b9a5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P04AtanH3 = N3.frac (16076492272375678678235628407050426053654038477175) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_64c62c9dea6253ce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2488468330199456361 : Int) * (16076492272375678678235628407050426053654038477175 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-40005841880503168899338295262659502290143460251212840635361307060175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P04AtanDown ^ 2)) * q11EdgeS003G028082P04AtanH3) = N3.frac (-40005841880503168899338295262659502290143460251212840635361307060175) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-40005841880503168899338295262659502290143460251212840635361307060175 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136047023958726190862069410865728412421204809342121403711160500692996421877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082P04AtanDown ^ 2)) * q11EdgeS003G028082P04AtanH3)) = N3.frac (136047023958726190862069410865728412421204809342121403711160500692996421877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136047023958726190862069410865728412421204809342121403711160500692996421877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136047023958726190862069410865728412421204809342121403711160500692996421877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082P04AtanDown ^ 2)) * q11EdgeS003G028082P04AtanH3)) = q11EdgeS003G028082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P04AtanDown ^ 2) 2 3 q11EdgeS003G028082P04AtanH3 q11EdgeS003G028082P04AtanH2 q11EdgeS003G028082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e37634f3683c17b6 : q11EdgeS003G028082P04AtanH1 = N3.frac (822353993183418764191691080427875286533478304990799574235735046674416416711695013568740692648952969) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G028082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P04AtanH1_exact : hsum (-q11EdgeS003G028082P04AtanDown ^ 2) 1 5 = q11EdgeS003G028082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G028082P04AtanDown = N3.frac (-1577487981) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1577487981 : Int) * (-1577487981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2488468330199456361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanDown) = N3.frac (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P04AtanDown ^ 2) = (q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanDown) := pow_two q11EdgeS003G028082P04AtanDown
  have hBridge8 : (q11EdgeS003G028082P04AtanDown ^ 2) = N3.frac (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P04AtanDown ^ 2)) = N3.frac (-2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P04AtanH1 = N3.frac (822353993183418764191691080427875286533478304990799574235735046674416416711695013568740692648952969) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e37634f3683c17b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P04AtanH2 = N3.frac (136047023958726190862069410865728412421204809342121403711160500692996421877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b3921d1db04b9a5c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2488468330199456361 : Int) * (136047023958726190862069410865728412421204809342121403711160500692996421877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-338548710539176797425482467425862854312038837247397958657445712725904617199396699903607209597 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P04AtanDown ^ 2)) * q11EdgeS003G028082P04AtanH2) = N3.frac (-338548710539176797425482467425862854312038837247397958657445712725904617199396699903607209597) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-338548710539176797425482467425862854312038837247397958657445712725904617199396699903607209597 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822353993183418764191691080427875286533478304990799574235735046674416416711695013568740692648952969 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082P04AtanDown ^ 2)) * q11EdgeS003G028082P04AtanH2)) = N3.frac (822353993183418764191691080427875286533478304990799574235735046674416416711695013568740692648952969) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822353993183418764191691080427875286533478304990799574235735046674416416711695013568740692648952969 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822353993183418764191691080427875286533478304990799574235735046674416416711695013568740692648952969 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082P04AtanDown ^ 2)) * q11EdgeS003G028082P04AtanH2)) = q11EdgeS003G028082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P04AtanDown ^ 2) 1 4 q11EdgeS003G028082P04AtanH2 q11EdgeS003G028082P04AtanH1 q11EdgeS003G028082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7cc937c89db23a91 : q11EdgeS003G028082P04AtanH0 = N3.frac (994165520929503723685125296906221227269500374726392943944614102593602841887769596939069407444264669286185079759047899321157) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G028082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P04AtanH0_exact : hsum (-q11EdgeS003G028082P04AtanDown ^ 2) 0 6 = q11EdgeS003G028082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G028082P04AtanDown = N3.frac (-1577487981) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1577487981 : Int) * (-1577487981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2488468330199456361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanDown) = N3.frac (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P04AtanDown ^ 2) = (q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanDown) := pow_two q11EdgeS003G028082P04AtanDown
  have hBridge8 : (q11EdgeS003G028082P04AtanDown ^ 2) = N3.frac (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P04AtanDown ^ 2)) = N3.frac (-2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P04AtanH0 = N3.frac (994165520929503723685125296906221227269500374726392943944614102593602841887769596939069407444264669286185079759047899321157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7cc937c89db23a91
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P04AtanH1 = N3.frac (822353993183418764191691080427875286533478304990799574235735046674416416711695013568740692648952969) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e37634f3683c17b6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2488468330199456361 : Int) * (822353993183418764191691080427875286533478304990799574235735046674416416711695013568740692648952969 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-682133956083332403584314938344347436355512858108495189749674546492588714262993344053568588395816637641450459885628603 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P04AtanDown ^ 2)) * q11EdgeS003G028082P04AtanH1) = N3.frac (-682133956083332403584314938344347436355512858108495189749674546492588714262993344053568588395816637641450459885628603) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-682133956083332403584314938344347436355512858108495189749674546492588714262993344053568588395816637641450459885628603 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994165520929503723685125296906221227269500374726392943944614102593602841887769596939069407444264669286185079759047899321157 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082P04AtanDown ^ 2)) * q11EdgeS003G028082P04AtanH1)) = N3.frac (994165520929503723685125296906221227269500374726392943944614102593602841887769596939069407444264669286185079759047899321157) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994165520929503723685125296906221227269500374726392943944614102593602841887769596939069407444264669286185079759047899321157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994165520929503723685125296906221227269500374726392943944614102593602841887769596939069407444264669286185079759047899321157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082P04AtanDown ^ 2)) * q11EdgeS003G028082P04AtanH1)) = q11EdgeS003G028082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P04AtanDown ^ 2) 0 5 q11EdgeS003G028082P04AtanH1 q11EdgeS003G028082P04AtanH0 q11EdgeS003G028082P04AtanH1_exact hBridge33
theorem q11EdgeS003G028082P04AtanP0_exact : (q11EdgeS003G028082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G028082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G028082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a1fe4c4add0056ca : q11EdgeS003G028082P04AtanP1 = N3.frac (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G028082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P04AtanP1_exact : (q11EdgeS003G028082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G028082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G028082P04AtanP1 = N3.frac (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a1fe4c4add0056ca
  have hBridge2 : q11EdgeS003G028082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082P04AtanDown = N3.frac (-1577487981) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1577487981 : Int) * (-1577487981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2488468330199456361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanDown) = N3.frac (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P04AtanDown ^ 2) = (q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanDown) := pow_two q11EdgeS003G028082P04AtanDown
  have hBridge10 : (q11EdgeS003G028082P04AtanDown ^ 2) = N3.frac (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2488468330199456361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2488468330199456361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P04AtanP0 * (q11EdgeS003G028082P04AtanDown ^ 2)) = N3.frac (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2488468330199456361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2488468330199456361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P04AtanP0 * (q11EdgeS003G028082P04AtanDown ^ 2)) = q11EdgeS003G028082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P04AtanDown ^ 2) 0 q11EdgeS003G028082P04AtanP0 q11EdgeS003G028082P04AtanP1 q11EdgeS003G028082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c0ff1398c9fad7dc : q11EdgeS003G028082P04AtanP2 = N3.frac (6192474630405670575170877099943362321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G028082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P04AtanP2_exact : (q11EdgeS003G028082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G028082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G028082P04AtanP2 = N3.frac (6192474630405670575170877099943362321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c0ff1398c9fad7dc
  have hBridge2 : q11EdgeS003G028082P04AtanP1 = N3.frac (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a1fe4c4add0056ca
  have hBridge3 : q11EdgeS003G028082P04AtanDown = N3.frac (-1577487981) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1577487981 : Int) * (-1577487981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2488468330199456361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanDown) = N3.frac (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P04AtanDown ^ 2) = (q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanDown) := pow_two q11EdgeS003G028082P04AtanDown
  have hBridge10 : (q11EdgeS003G028082P04AtanDown ^ 2) = N3.frac (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2488468330199456361 : Int) * (2488468330199456361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (6192474630405670575170877099943362321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P04AtanP1 * (q11EdgeS003G028082P04AtanDown ^ 2)) = N3.frac (6192474630405670575170877099943362321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6192474630405670575170877099943362321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (6192474630405670575170877099943362321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P04AtanP1 * (q11EdgeS003G028082P04AtanDown ^ 2)) = q11EdgeS003G028082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P04AtanDown ^ 2) 1 q11EdgeS003G028082P04AtanP1 q11EdgeS003G028082P04AtanP2 q11EdgeS003G028082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fe3f2fe1f6c68573 : q11EdgeS003G028082P04AtanP3 = N3.frac (15409777003328094734091147008219662029056730284651173881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G028082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P04AtanP3_exact : (q11EdgeS003G028082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G028082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G028082P04AtanP3 = N3.frac (15409777003328094734091147008219662029056730284651173881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fe3f2fe1f6c68573
  have hBridge2 : q11EdgeS003G028082P04AtanP2 = N3.frac (6192474630405670575170877099943362321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c0ff1398c9fad7dc
  have hBridge3 : q11EdgeS003G028082P04AtanDown = N3.frac (-1577487981) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1577487981 : Int) * (-1577487981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2488468330199456361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanDown) = N3.frac (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P04AtanDown ^ 2) = (q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanDown) := pow_two q11EdgeS003G028082P04AtanDown
  have hBridge10 : (q11EdgeS003G028082P04AtanDown ^ 2) = N3.frac (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6192474630405670575170877099943362321 : Int) * (2488468330199456361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (15409777003328094734091147008219662029056730284651173881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P04AtanP2 * (q11EdgeS003G028082P04AtanDown ^ 2)) = N3.frac (15409777003328094734091147008219662029056730284651173881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15409777003328094734091147008219662029056730284651173881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (15409777003328094734091147008219662029056730284651173881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P04AtanP2 * (q11EdgeS003G028082P04AtanDown ^ 2)) = q11EdgeS003G028082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P04AtanDown ^ 2) 2 q11EdgeS003G028082P04AtanP2 q11EdgeS003G028082P04AtanP3 q11EdgeS003G028082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_da64d062054675bf : q11EdgeS003G028082P04AtanP4 = N3.frac (38346742048217846389930897328053961467186743963671862985326706026682507041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G028082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P04AtanP4_exact : (q11EdgeS003G028082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G028082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G028082P04AtanP4 = N3.frac (38346742048217846389930897328053961467186743963671862985326706026682507041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_da64d062054675bf
  have hBridge2 : q11EdgeS003G028082P04AtanP3 = N3.frac (15409777003328094734091147008219662029056730284651173881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fe3f2fe1f6c68573
  have hBridge3 : q11EdgeS003G028082P04AtanDown = N3.frac (-1577487981) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1577487981 : Int) * (-1577487981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2488468330199456361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanDown) = N3.frac (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P04AtanDown ^ 2) = (q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanDown) := pow_two q11EdgeS003G028082P04AtanDown
  have hBridge10 : (q11EdgeS003G028082P04AtanDown ^ 2) = N3.frac (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15409777003328094734091147008219662029056730284651173881 : Int) * (2488468330199456361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (38346742048217846389930897328053961467186743963671862985326706026682507041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P04AtanP3 * (q11EdgeS003G028082P04AtanDown ^ 2)) = N3.frac (38346742048217846389930897328053961467186743963671862985326706026682507041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38346742048217846389930897328053961467186743963671862985326706026682507041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (38346742048217846389930897328053961467186743963671862985326706026682507041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P04AtanP3 * (q11EdgeS003G028082P04AtanDown ^ 2)) = q11EdgeS003G028082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P04AtanDown ^ 2) 3 q11EdgeS003G028082P04AtanP3 q11EdgeS003G028082P04AtanP4 q11EdgeS003G028082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c5d6190d63d26931 : q11EdgeS003G028082P04AtanP5 = N3.frac (95424653153317945307291087065536507464652812915295390409517468639763414916729373286754737801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G028082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P04AtanP5_exact : (q11EdgeS003G028082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G028082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G028082P04AtanP5 = N3.frac (95424653153317945307291087065536507464652812915295390409517468639763414916729373286754737801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c5d6190d63d26931
  have hBridge2 : q11EdgeS003G028082P04AtanP4 = N3.frac (38346742048217846389930897328053961467186743963671862985326706026682507041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_da64d062054675bf
  have hBridge3 : q11EdgeS003G028082P04AtanDown = N3.frac (-1577487981) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1577487981 : Int) * (-1577487981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2488468330199456361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanDown) = N3.frac (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P04AtanDown ^ 2) = (q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanDown) := pow_two q11EdgeS003G028082P04AtanDown
  have hBridge10 : (q11EdgeS003G028082P04AtanDown ^ 2) = N3.frac (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38346742048217846389930897328053961467186743963671862985326706026682507041 : Int) * (2488468330199456361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (95424653153317945307291087065536507464652812915295390409517468639763414916729373286754737801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P04AtanP4 * (q11EdgeS003G028082P04AtanDown ^ 2)) = N3.frac (95424653153317945307291087065536507464652812915295390409517468639763414916729373286754737801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95424653153317945307291087065536507464652812915295390409517468639763414916729373286754737801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (95424653153317945307291087065536507464652812915295390409517468639763414916729373286754737801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P04AtanP4 * (q11EdgeS003G028082P04AtanDown ^ 2)) = q11EdgeS003G028082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P04AtanDown ^ 2) 4 q11EdgeS003G028082P04AtanP4 q11EdgeS003G028082P04AtanP5 q11EdgeS003G028082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c54397cd156d5fc6 : q11EdgeS003G028082P04AtanP6 = N3.frac (237461227292299395385513960700849540278423199676676537821568571102976090773749463245061132312829051831296602161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G028082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P04AtanP6_exact : (q11EdgeS003G028082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G028082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G028082P04AtanP6 = N3.frac (237461227292299395385513960700849540278423199676676537821568571102976090773749463245061132312829051831296602161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c54397cd156d5fc6
  have hBridge2 : q11EdgeS003G028082P04AtanP5 = N3.frac (95424653153317945307291087065536507464652812915295390409517468639763414916729373286754737801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c5d6190d63d26931
  have hBridge3 : q11EdgeS003G028082P04AtanDown = N3.frac (-1577487981) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1577487981 : Int) * (-1577487981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2488468330199456361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanDown) = N3.frac (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P04AtanDown ^ 2) = (q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanDown) := pow_two q11EdgeS003G028082P04AtanDown
  have hBridge10 : (q11EdgeS003G028082P04AtanDown ^ 2) = N3.frac (2488468330199456361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95424653153317945307291087065536507464652812915295390409517468639763414916729373286754737801 : Int) * (2488468330199456361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (237461227292299395385513960700849540278423199676676537821568571102976090773749463245061132312829051831296602161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P04AtanP5 * (q11EdgeS003G028082P04AtanDown ^ 2)) = N3.frac (237461227292299395385513960700849540278423199676676537821568571102976090773749463245061132312829051831296602161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (237461227292299395385513960700849540278423199676676537821568571102976090773749463245061132312829051831296602161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (237461227292299395385513960700849540278423199676676537821568571102976090773749463245061132312829051831296602161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P04AtanP5 * (q11EdgeS003G028082P04AtanDown ^ 2)) = q11EdgeS003G028082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P04AtanDown ^ 2) 5 q11EdgeS003G028082P04AtanP5 q11EdgeS003G028082P04AtanP6 q11EdgeS003G028082P04AtanP5_exact hBridge19
def q11EdgeS003G028082P04AtanSeries : QI := ⟨((-24647209781859659717912615375853412632313067472971777126981079285397573837099128361049004229324792249953152586798844610816336987593335444162105321723074969181 : Rat) / (5005 * 2 ^ 520)), ((-24647209766235308223581074257788518208762251467224211465797245100109198819661389644685427483196075722758078946158739018354097588022926069835016696325674893731 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G028082P04AtanShifted : QI := ⟨((399005841840718574547856350183622892102000621636589294654003415098084432635179510681033670014444789541330865178501226800726958348954454351453488087124192054929211316682396211 : Rat) / (477313995361328125 * 2 ^ 520)), ((399005841842208628824197774496883790315104414733622789480665226722850364583980267929872783286065920014283563375117464978991920300981276543531399862268385883295675265084517837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G028082P04AtanPositive : QI := ⟨((2174480044653402141172798739710382704899277009036591272506866142907440430325431026804416766458366007928680528402421767733255770305655622946146797024244385688202649149598372403 : Rat) / (477313995361328125 * 2 ^ 520)), ((2174480044654892195457331824019903698142088809349935834211950101252429131909913720701916454555489836475228610005083581064790826184711664215925274983894657712685067738292907469 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G028082P04AtanValue : QI := ⟨((1459329424411 : Rat) / 1099511627776), ((1459329424413 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_42d0227a5285545e : q11EdgeS003G028082P04AtanSeries.lo = N3.frac (-24647209781859659717912615375853412632313067472971777126981079285397573837099128361049004229324792249953152586798844610816336987593335444162105321723074969181) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0f028675ff876cdf : q11EdgeS003G028082P04AtanSeries.hi = N3.frac (-24647209766235308223581074257788518208762251467224211465797245100109198819661389644685427483196075722758078946158739018354097588022926069835016696325674893731) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P04AtanSeries_exact : atser q11EdgeS003G028082P04AtanRatio = q11EdgeS003G028082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G028082P04AtanRatio q11EdgeS003G028082P04AtanDown q11EdgeS003G028082P04AtanUp q11EdgeS003G028082P04AtanH0 q11EdgeS003G028082P04AtanP6 q11EdgeS003G028082P04AtanSeries
    q11EdgeS003G028082P04AtanDown_exact q11EdgeS003G028082P04AtanUp_exact q11EdgeS003G028082P04AtanH0_exact q11EdgeS003G028082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P04AtanDown = N3.frac (-1577487981) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G028082P04AtanUp = N3.frac (-394371995) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G028082P04AtanH0 = N3.frac (994165520929503723685125296906221227269500374726392943944614102593602841887769596939069407444264669286185079759047899321157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7cc937c89db23a91
  have hBridge7 : q11EdgeS003G028082P04AtanP6 = N3.frac (237461227292299395385513960700849540278423199676676537821568571102976090773749463245061132312829051831296602161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c54397cd156d5fc6
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-1577487981 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1577487980 rfl
  have hBridge11 : q11EdgeS003G028082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-1577487981 : Int) * (994165520929503723685125296906221227269500374726392943944614102593602841887769596939069407444264669286185079759047899321157 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-1568284160390896072408030184348620470144706289005881032555835476524509410565399890068596379568119443181896812661424437182423226514017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanH0) = N3.frac (-1568284160390896072408030184348620470144706289005881032555835476524509410565399890068596379568119443181896812661424437182423226514017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G028082P04AtanDown) = N3.frac (1577487981) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-1577487981) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1577487981 : Int) * (237461227292299395385513960700849540278423199676676537821568571102976090773749463245061132312829051831296602161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (374592232007111470074215134513296486278587991121520324438216343482288696525954768574285193833738561371496429555116126941 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G028082P04AtanDown) * q11EdgeS003G028082P04AtanP6) = N3.frac (374592232007111470074215134513296486278587991121520324438216343482288696525954768574285193833738561371496429555116126941) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (374592232007111470074215134513296486278587991121520324438216343482288696525954768574285193833738561371496429555116126941 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (374592232007111470074215134513296486278587991121520324438216343482288696525954768574285193833738561371496429555116126941 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G028082P04AtanDown) * q11EdgeS003G028082P04AtanP6) / (13 : Rat)) = N3.frac (374592232007111470074215134513296486278587991121520324438216343482288696525954768574285193833738561371496429555116126941) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-1568284160390896072408030184348620470144706289005881032555835476524509410565399890068596379568119443181896812661424437182423226514017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (374592232007111470074215134513296486278587991121520324438216343482288696525954768574285193833738561371496429555116126941 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-24647209781859659717912615375853412632313067472971777126981079285397573837099128361049004229324792249953152586798844610816336987593335444162105321723074969181 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanH0) - (((-q11EdgeS003G028082P04AtanDown) * q11EdgeS003G028082P04AtanP6) / (13 : Rat))) = N3.frac (-24647209781859659717912615375853412632313067472971777126981079285397573837099128361049004229324792249953152586798844610816336987593335444162105321723074969181) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-1568284160390896072408030184348620470144706289005881032555835476524509410565399890068596379568119443181896812661424437182423226514017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (374592232007111470074215134513296486278587991121520324438216343482288696525954768574285193833738561371496429555116126941 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-24647209781859659717912615375853412343877048827495945169835425710159279402586375197478354411898207768590856261813672808616737735614643188109854564283657224611 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanH0) + (((-q11EdgeS003G028082P04AtanDown) * q11EdgeS003G028082P04AtanP6) / (13 : Rat))) = N3.frac (-24647209781859659717912615375853412343877048827495945169835425710159279402586375197478354411898207768590856261813672808616737735614643188109854564283657224611) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-394371995 : Int) * 1099511627776 - (-1577487981 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G028082P04AtanUp - q11EdgeS003G028082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-24647209781859659717912615375853412343877048827495945169835425710159279402586375197478354411898207768590856261813672808616737735614643188109854564283657224611 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-24647209766235308223581074257788518208762251467224211465797245100109198819661389644685427483196075722758078946158739018354097588022926069835016696325674893731 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanH0) + (((-q11EdgeS003G028082P04AtanDown) * q11EdgeS003G028082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G028082P04AtanUp - q11EdgeS003G028082P04AtanDown)) = N3.frac (-24647209766235308223581074257788518208762251467224211465797245100109198819661389644685427483196075722758078946158739018354097588022926069835016696325674893731) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G028082P04AtanSeries.lo = N3.frac (-24647209781859659717912615375853412632313067472971777126981079285397573837099128361049004229324792249953152586798844610816336987593335444162105321723074969181) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42d0227a5285545e
  have hBridge53 : q11EdgeS003G028082P04AtanSeries.hi = N3.frac (-24647209766235308223581074257788518208762251467224211465797245100109198819661389644685427483196075722758078946158739018354097588022926069835016696325674893731) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f028675ff876cdf
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-24647209781859659717912615375853412632313067472971777126981079285397573837099128361049004229324792249953152586798844610816336987593335444162105321723074969181 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-24647209781859659717912615375853412632313067472971777126981079285397573837099128361049004229324792249953152586798844610816336987593335444162105321723074969181 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanH0) - (((-q11EdgeS003G028082P04AtanDown) * q11EdgeS003G028082P04AtanP6) / (13 : Rat))) = q11EdgeS003G028082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-24647209766235308223581074257788518208762251467224211465797245100109198819661389644685427483196075722758078946158739018354097588022926069835016696325674893731 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-24647209766235308223581074257788518208762251467224211465797245100109198819661389644685427483196075722758078946158739018354097588022926069835016696325674893731 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G028082P04AtanDown * q11EdgeS003G028082P04AtanH0) + (((-q11EdgeS003G028082P04AtanDown) * q11EdgeS003G028082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G028082P04AtanUp - q11EdgeS003G028082P04AtanDown)) = q11EdgeS003G028082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4ed941551dd7e509 : q11EdgeS003G028082P04AtanShifted.lo = N3.frac (399005841840718574547856350183622892102000621636589294654003415098084432635179510681033670014444789541330865178501226800726958348954454351453488087124192054929211316682396211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_89744dd66147edb9 : q11EdgeS003G028082P04AtanShifted.hi = N3.frac (399005841842208628824197774496883790315104414733622789480665226722850364583980267929872783286065920014283563375117464978991920300981276543531399862268385883295675265084517837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P04AtanShifted_exact : atanS q11EdgeS003G028082P04AtanReduced = q11EdgeS003G028082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G028082P04AtanReduced q11EdgeS003G028082P04AtanRatio q11EdgeS003G028082P04AtanIndex q11EdgeS003G028082P04AtanSeries q11EdgeS003G028082P04AtanShifted
    q11EdgeS003G028082P04AtanIndex_exact q11EdgeS003G028082P04AtanRatio_exact q11EdgeS003G028082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G028082P04AtanSeries.lo = N3.frac (-24647209781859659717912615375853412632313067472971777126981079285397573837099128361049004229324792249953152586798844610816336987593335444162105321723074969181) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42d0227a5285545e
  have hBridge9 : q11EdgeS003G028082P04AtanSeries.hi = N3.frac (-24647209766235308223581074257788518208762251467224211465797245100109198819661389644685427483196075722758078946158739018354097588022926069835016696325674893731) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f028675ff876cdf
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-24647209781859659717912615375853412632313067472971777126981079285397573837099128361049004229324792249953152586798844610816336987593335444162105321723074969181 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (399005841840718574547856350183622892102000621636589294654003415098084432635179510681033670014444789541330865178501226800726958348954454351453488087124192054929211316682396211 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G028082P04AtanSeries.lo) = N3.frac (399005841840718574547856350183622892102000621636589294654003415098084432635179510681033670014444789541330865178501226800726958348954454351453488087124192054929211316682396211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-24647209766235308223581074257788518208762251467224211465797245100109198819661389644685427483196075722758078946158739018354097588022926069835016696325674893731 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (399005841842208628824197774496883790315104414733622789480665226722850364583980267929872783286065920014283563375117464978991920300981276543531399862268385883295675265084517837 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G028082P04AtanSeries.hi) = N3.frac (399005841842208628824197774496883790315104414733622789480665226722850364583980267929872783286065920014283563375117464978991920300981276543531399862268385883295675265084517837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G028082P04AtanShifted.lo = N3.frac (399005841840718574547856350183622892102000621636589294654003415098084432635179510681033670014444789541330865178501226800726958348954454351453488087124192054929211316682396211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ed941551dd7e509
  have hBridge21 : q11EdgeS003G028082P04AtanShifted.hi = N3.frac (399005841842208628824197774496883790315104414733622789480665226722850364583980267929872783286065920014283563375117464978991920300981276543531399862268385883295675265084517837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89744dd66147edb9
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (399005841840718574547856350183622892102000621636589294654003415098084432635179510681033670014444789541330865178501226800726958348954454351453488087124192054929211316682396211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (399005841840718574547856350183622892102000621636589294654003415098084432635179510681033670014444789541330865178501226800726958348954454351453488087124192054929211316682396211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G028082P04AtanSeries.lo) = q11EdgeS003G028082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (399005841842208628824197774496883790315104414733622789480665226722850364583980267929872783286065920014283563375117464978991920300981276543531399862268385883295675265084517837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (399005841842208628824197774496883790315104414733622789480665226722850364583980267929872783286065920014283563375117464978991920300981276543531399862268385883295675265084517837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G028082P04AtanSeries.hi) = q11EdgeS003G028082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G028082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_286cf98f944960d4 : q11EdgeS003G028082P04AtanPositive.lo = N3.frac (2174480044653402141172798739710382704899277009036591272506866142907440430325431026804416766458366007928680528402421767733255770305655622946146797024244385688202649149598372403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_21fc0c28c2f608cf : q11EdgeS003G028082P04AtanPositive.hi = N3.frac (2174480044654892195457331824019903698142088809349935834211950101252429131909913720701916454555489836475228610005083581064790826184711664215925274983894657712685067738292907469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P04AtanPositive_exact : atanP q11EdgeS003G028082P04AtanMagnitude = q11EdgeS003G028082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G028082P04AtanMagnitude q11EdgeS003G028082P04AtanReduced q11EdgeS003G028082P04AtanShifted q11EdgeS003G028082P04AtanPositive
    q11EdgeS003G028082P04AtanReduced_exact q11EdgeS003G028082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P04AtanMagnitude = N3.frac (325659999717376383691) (80918746130000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt7 : (1 : Int) * 80918746130000000000 < (325659999717376383691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 244741253587376383690 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G028082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G028082P04AtanShifted.lo = N3.frac (399005841840718574547856350183622892102000621636589294654003415098084432635179510681033670014444789541330865178501226800726958348954454351453488087124192054929211316682396211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ed941551dd7e509
  have hBridge24 : q11EdgeS003G028082P04AtanShifted.hi = N3.frac (399005841842208628824197774496883790315104414733622789480665226722850364583980267929872783286065920014283563375117464978991920300981276543531399862268385883295675265084517837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89744dd66147edb9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (399005841842208628824197774496883790315104414733622789480665226722850364583980267929872783286065920014283563375117464978991920300981276543531399862268385883295675265084517837 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2174480044653402141172798739710382704899277009036591272506866142907440430325431026804416766458366007928680528402421767733255770305655622946146797024244385688202649149598372403 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G028082P04AtanShifted.hi) = N3.frac (2174480044653402141172798739710382704899277009036591272506866142907440430325431026804416766458366007928680528402421767733255770305655622946146797024244385688202649149598372403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (399005841840718574547856350183622892102000621636589294654003415098084432635179510681033670014444789541330865178501226800726958348954454351453488087124192054929211316682396211 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2174480044654892195457331824019903698142088809349935834211950101252429131909913720701916454555489836475228610005083581064790826184711664215925274983894657712685067738292907469 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G028082P04AtanShifted.lo) = N3.frac (2174480044654892195457331824019903698142088809349935834211950101252429131909913720701916454555489836475228610005083581064790826184711664215925274983894657712685067738292907469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G028082P04AtanPositive.lo = N3.frac (2174480044653402141172798739710382704899277009036591272506866142907440430325431026804416766458366007928680528402421767733255770305655622946146797024244385688202649149598372403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_286cf98f944960d4
  have hBridge46 : q11EdgeS003G028082P04AtanPositive.hi = N3.frac (2174480044654892195457331824019903698142088809349935834211950101252429131909913720701916454555489836475228610005083581064790826184711664215925274983894657712685067738292907469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21fc0c28c2f608cf
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2174480044653402141172798739710382704899277009036591272506866142907440430325431026804416766458366007928680528402421767733255770305655622946146797024244385688202649149598372403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2174480044653402141172798739710382704899277009036591272506866142907440430325431026804416766458366007928680528402421767733255770305655622946146797024244385688202649149598372403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G028082P04AtanShifted.hi) = q11EdgeS003G028082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2174480044654892195457331824019903698142088809349935834211950101252429131909913720701916454555489836475228610005083581064790826184711664215925274983894657712685067738292907469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2174480044654892195457331824019903698142088809349935834211950101252429131909913720701916454555489836475228610005083581064790826184711664215925274983894657712685067738292907469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G028082P04AtanShifted.lo) = q11EdgeS003G028082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G028082P04AtanValue_exact : atanI q11EdgeS003G028082P04AtanArgument = q11EdgeS003G028082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G028082P04AtanArgument q11EdgeS003G028082P04AtanMagnitude q11EdgeS003G028082P04AtanPositive q11EdgeS003G028082P04AtanValue
    q11EdgeS003G028082P04AtanMagnitude_exact q11EdgeS003G028082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P04AtanArgument = N3.frac (325659999717376383691) (80918746130000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt7 : (0 : Int) * 80918746130000000000 ≤ (325659999717376383691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 325659999717376383691 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G028082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082P04AtanPositive.lo = N3.frac (2174480044653402141172798739710382704899277009036591272506866142907440430325431026804416766458366007928680528402421767733255770305655622946146797024244385688202649149598372403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_286cf98f944960d4
  have hBridge10 : q11EdgeS003G028082P04AtanPositive.hi = N3.frac (2174480044654892195457331824019903698142088809349935834211950101252429131909913720701916454555489836475228610005083581064790826184711664215925274983894657712685067738292907469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21fc0c28c2f608cf
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1459329424411 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2174480044653402141172798739710382704899277009036591272506866142907440430325431026804416766458366007928680528402421767733255770305655622946146797024244385688202649149598372403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 719575506838068717191498988298336511817958353225833532781866007018752997045489824674470699832594909331176252969938688103074990634509376833166619416755998230328577462766665728 rfl
  have hInt13 : (2174480044653402141172798739710382704899277009036591272506866142907440430325431026804416766458366007928680528402421767733255770305655622946146797024244385688202649149598372403 : Int) * 1099511627776 < ((1459329424411 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 918756492413950288750102454963876863866470990818720394354521322713361968055049790044605981376520121322842532435905127437038246266706262390024308641726689769671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G028082P04AtanPositive.lo) = N3.frac (1459329424411) 1099511627776 := root129_rdn_cert (1459329424411 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1459329424413 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2174480044654892195457331824019903698142088809349935834211950101252429131909913720701916454555489836475228610005083581064790826184711664215925274983894657712685067738292907469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 719575519447624300537169840284422509880074904295416700289384928769915182086373966076306727675697267469926698156061714950988276594061993956785532678132296579257458715938258943 rfl
  have hInt17 : (2174480044654892195457331824019903698142088809349935834211950101252429131909913720701916454555489836475228610005083581064790826184711664215925274983894657712685067738292907469 : Int) * 1099511627776 ≤ (1459329424413 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 918756479804394705404431602977790865804354439749137226847002400962199783014165648642769953533417763184092087249782100589124960307153645266405395380350391420742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G028082P04AtanPositive.hi) = N3.frac (1459329424413) 1099511627776 := root129_rup_cert (1459329424413 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G028082P04AtanValue.lo = N3.frac (1459329424411) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G028082P04AtanValue.hi = N3.frac (1459329424413) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1459329424411 : Int) * 1099511627776 = (1459329424411 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G028082P04AtanPositive.lo) = q11EdgeS003G028082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1459329424413 : Int) * 1099511627776 = (1459329424413 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G028082P04AtanPositive.hi) = q11EdgeS003G028082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G028082P04 : EV := ⟨⟨((-318505719305 : Rat) / 1099511627776), ((-318505719275 : Rat) / 1099511627776)⟩, ⟨((1070381723119 : Rat) / 2199023255552), ((535190861577 : Rat) / 1099511627776)⟩, ⟨((1459329424411 : Rat) / 1099511627776), ((1459329424413 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G028082P04AtU_exact : edge q11EdgeS003G028082P04U q11EdgeS003G028082Y = q11EdgeS003G028082P04 := by
  refine q11Edge082_exact q11EdgeS003G028082P04U q11EdgeS003G028082Y q11EdgeS003G028082P04LogArgument q11EdgeS003G028082P04AtanArgument q11EdgeS003G028082P04LogValue q11EdgeS003G028082P04AtanValue q11EdgeS003G028082P04
    q11EdgeS003G028082P04LogArgument_exact q11EdgeS003G028082P04AtanArgument_exact q11EdgeS003G028082P04LogValue_exact q11EdgeS003G028082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P04U = N3.frac (325659999717376383691) (206243057412379045000) := rfl
  have hBridge5 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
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
  have hInt17 : 0 < (206243057412379045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206243057412379044999 rfl
  have hInt18 : (0 : Int) * 206243057412379045000 ≤ (325659999717376383691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 325659999717376383691 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G028082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (41248611482475809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41248611482475808 rfl
  have hInt22 : (0 : Int) * 41248611482475809 ≤ (16183749226000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16183749226000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G028082P04LogValue.lo = N3.frac (1070381723119) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G028082P04LogValue.hi = N3.frac (535190861577) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1070381723119 : Int) * (2199023255552 : Int) = (1070381723119 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P04LogValue.lo) = N3.frac (1070381723119) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (535190861577 : Int) * (1099511627776 : Int) = (535190861577 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P04LogValue.hi) = N3.frac (535190861577) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G028082P04AtanValue.lo = N3.frac (1459329424411) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G028082P04AtanValue.hi = N3.frac (1459329424413) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1070381723119 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1128641532433 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1128641532433) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (453533279545967812521324707840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (325659999717376383691 : Int) * (-1128641532433 : Int) * (453533279545967812521324707840000 : Int) = (-367553401133150028587254028750203 : Int) * 206243057412379045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P04LogValue.lo) - (1 : Rat))) = N3.frac (-367553401133150028587254028750203) (453533279545967812521324707840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16183749226000000 : Int) * (1459329424411 : Int) * (354322874645287353532284928 : Int) = (184511105021801146530359375 : Int) * 41248611482475809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G028082Y * q11EdgeS003G028082P04AtanValue.lo) = N3.frac (184511105021801146530359375) (354322874645287353532284928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (453533279545967812521324707840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (453533279545967812521324707840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-367553401133150028587254028750203 : Int) * 354322874645287353532284928 + (184511105021801146530359375 : Int) * 453533279545967812521324707840000) * (453533279545967812521324707840000 : Int) = (-131379186705244561028394028750203 : Int) * 453533279545967812521324707840000 * 354322874645287353532284928 := rfl
  have hBridge57 : ((q11EdgeS003G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P04AtanValue.lo)) = N3.frac (-131379186705244561028394028750203) (453533279545967812521324707840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((535190861577 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-564320766199 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P04LogValue.hi) - (1 : Rat)) = N3.frac (-564320766199) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (226766639772983906260662353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (325659999717376383691 : Int) * (-564320766199 : Int) * (226766639772983906260662353920000 : Int) = (-183776700560875964298572927660509 : Int) * 206243057412379045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P04LogValue.hi) - (1 : Rat))) = N3.frac (-183776700560875964298572927660509) (226766639772983906260662353920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16183749226000000 : Int) * (1459329424413 : Int) * (354322874645287353532284928 : Int) = (184511105022054017612015625 : Int) * 41248611482475809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G028082Y * q11EdgeS003G028082P04AtanValue.hi) = N3.frac (184511105022054017612015625) (354322874645287353532284928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (226766639772983906260662353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (226766639772983906260662353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-183776700560875964298572927660509 : Int) * 354322874645287353532284928 + (184511105022054017612015625 : Int) * 226766639772983906260662353920000) * (226766639772983906260662353920000 : Int) = (-65689593346761393026882927660509 : Int) * 226766639772983906260662353920000 * 354322874645287353532284928 := rfl
  have hBridge77 : ((q11EdgeS003G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P04AtanValue.hi)) = N3.frac (-65689593346761393026882927660509) (226766639772983906260662353920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (453533279545967812521324707840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-318505719305 : Int) * 453533279545967812521324707840000 ≤ (-131379186705244561028394028750203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 373656326981820615793929430761472 rfl
  have hInt80 : (-131379186705244561028394028750203 : Int) * 1099511627776 < ((-318505719305 : Int)+1) * 453533279545967812521324707840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79876952564147196727395277078527 rfl
  have hBridge81 : (rdn ((q11EdgeS003G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P04AtanValue.lo))) = N3.frac (-318505719305) 1099511627776 := root129_rdn_cert (-318505719305 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (226766639772983906260662353920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-318505719275 : Int)-1) * 226766639772983906260662353920000 < (-65689593346761393026882927660509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54709551463079060074172059222015 rfl
  have hInt84 : (-65689593346761393026882927660509 : Int) * 1099511627776 ≤ (-318505719275 : Int) * 226766639772983906260662353920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172057088309904846186490294697984 rfl
  have hBridge85 : (rup ((q11EdgeS003G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P04AtanValue.hi))) = N3.frac (-318505719275) 1099511627776 := root129_rup_cert (-318505719275 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G028082P04.g.lo = N3.frac (-318505719305) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-318505719305 : Int) * 1099511627776 = (-318505719305 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P04AtanValue.lo))) = q11EdgeS003G028082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G028082P04.g.hi = N3.frac (-318505719275) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-318505719275 : Int) * 1099511627776 = (-318505719275 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P04AtanValue.hi))) = q11EdgeS003G028082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G028082P04.l.lo = N3.frac (1070381723119) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1070381723119 : Int) * 2199023255552 = (1070381723119 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P04LogValue.lo) = q11EdgeS003G028082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G028082P04.l.hi = N3.frac (535190861577) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (535190861577 : Int) * 1099511627776 = (535190861577 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P04LogValue.hi) = q11EdgeS003G028082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G028082P04.a.lo = N3.frac (1459329424411) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1459329424411 : Int) * 1099511627776 = (1459329424411 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G028082P04AtanValue.lo = q11EdgeS003G028082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G028082P04.a.hi = N3.frac (1459329424413) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1459329424413 : Int) * 1099511627776 = (1459329424413 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G028082P04AtanValue.hi = q11EdgeS003G028082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G028082P04_exact : edge (q11EdgeS003G028082X - pinnedEdge 4) q11EdgeS003G028082Y = q11EdgeS003G028082P04 := by
  rw [q11EdgeS003G028082P04U_exact]
  exact q11EdgeS003G028082P04AtU_exact

end Li2Lean.P0.Q11Data
end
