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
def q11EdgeS003G028082P02U : Rat := ((377220764070471144941 : Rat) / 206243057412379045000)
def q11EdgeS003G028082P02LogArgument : Rat := ((148843348321161444251063692117295429893481 : Rat) / 42536198730805878937137606755112025000000)
def q11EdgeS003G028082P02AtanArgument : Rat := ((377220764070471144941 : Rat) / 80918746130000000000)
theorem q11EdgeS003G028082P02U_exact : q11EdgeS003G028082X - pinnedEdge 2 = q11EdgeS003G028082P02U := by
  have hBridge1 : q11EdgeS003G028082X = N3.frac (480342292776660667441) (206243057412379045000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((480342292776660667441 : Int) * 32 - (16 : Int) * 206243057412379045000) * (206243057412379045000 : Int) = (377220764070471144941 : Int) * 206243057412379045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G028082X - pinnedEdge 2) = N3.frac (377220764070471144941) (206243057412379045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G028082P02U = N3.frac (377220764070471144941) (206243057412379045000) := rfl
  have hInt9 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (377220764070471144941 : Int) * 206243057412379045000 = (377220764070471144941 : Int) * 206243057412379045000 := rfl
  have hBridge12 : (q11EdgeS003G028082X - pinnedEdge 2) = q11EdgeS003G028082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G028082P02LogArgument_exact : q11EdgeS003G028082P02U ^ 2 + q11EdgeS003G028082Y ^ 2 = q11EdgeS003G028082P02LogArgument := by
  have hBridge1 : q11EdgeS003G028082P02U = N3.frac (377220764070471144941) (206243057412379045000) := rfl
  have hInt2 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (377220764070471144941 : Int) * (377220764070471144941 : Int) * (42536198730805878937137606755112025000000 : Int) = (142295504845910054274163692117295429893481 : Int) * 206243057412379045000 * 206243057412379045000 := rfl
  have hBridge6 : (q11EdgeS003G028082P02U * q11EdgeS003G028082P02U) = N3.frac (142295504845910054274163692117295429893481) (42536198730805878937137606755112025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P02U ^ 2) = (q11EdgeS003G028082P02U * q11EdgeS003G028082P02U) := pow_two q11EdgeS003G028082P02U
  have hBridge8 : (q11EdgeS003G028082P02U ^ 2) = N3.frac (142295504845910054274163692117295429893481) (42536198730805878937137606755112025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((142295504845910054274163692117295429893481 : Int) * 1701447949232235157485504270204481 + (261913739010055599076000000000000 : Int) * 42536198730805878937137606755112025000000) * (42536198730805878937137606755112025000000 : Int) = (148843348321161444251063692117295429893481 : Int) * 42536198730805878937137606755112025000000 * 1701447949232235157485504270204481 := rfl
  have hBridge21 : ((q11EdgeS003G028082P02U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = N3.frac (148843348321161444251063692117295429893481) (42536198730805878937137606755112025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G028082P02LogArgument = N3.frac (148843348321161444251063692117295429893481) (42536198730805878937137606755112025000000) := rfl
  have hInt23 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148843348321161444251063692117295429893481 : Int) * 42536198730805878937137606755112025000000 = (148843348321161444251063692117295429893481 : Int) * 42536198730805878937137606755112025000000 := rfl
  have hBridge26 : ((q11EdgeS003G028082P02U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = q11EdgeS003G028082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G028082P02AtanArgument_exact : q11EdgeS003G028082P02U / q11EdgeS003G028082Y = q11EdgeS003G028082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G028082P02U = N3.frac (377220764070471144941) (206243057412379045000) := rfl
  have hBridge2 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16183749226000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (377220764070471144941 : Int) * 41248611482475809 * (80918746130000000000 : Int) = (377220764070471144941 : Int) * 206243057412379045000 * (16183749226000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G028082P02U / q11EdgeS003G028082Y) = N3.frac (377220764070471144941) (80918746130000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G028082P02AtanArgument = N3.frac (377220764070471144941) (80918746130000000000) := rfl
  have hInt10 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (377220764070471144941 : Int) * 80918746130000000000 = (377220764070471144941 : Int) * 80918746130000000000 := rfl
  have hBridge13 : (q11EdgeS003G028082P02U / q11EdgeS003G028082Y) = q11EdgeS003G028082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G028082P02LogK : Int := 2
def q11EdgeS003G028082P02LogDown : Rat := ((240464294353 : Rat) / 274877906944)
def q11EdgeS003G028082P02LogUp : Rat := ((961857177413 : Rat) / 1099511627776)
def q11EdgeS003G028082P02LogY : Rat := ((-34413612591 : Rat) / 515342201297)
theorem q11EdgeS003G028082P02LogK_exact : logRed q11EdgeS003G028082P02LogArgument = q11EdgeS003G028082P02LogK := by
  have hBridge1 : q11EdgeS003G028082P02LogArgument = N3.frac (148843348321161444251063692117295429893481) (42536198730805878937137606755112025000000) := rfl
  have hInt2 : (42536198730805878937137606755112025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (340810366451729340333745267341459784921 : Int) * 148843348321161444251063692117295429893481 + (-1192569096412916787089624020692953662408 : Int) * 42536198730805878937137606755112025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G028082P02LogArgument.num = (148843348321161444251063692117295429893481 : Int) ∧ q11EdgeS003G028082P02LogArgument.den = (42536198730805878937137606755112025000000 : Nat) := N3.canonical hInt2 (340810366451729340333745267341459784921) (-1192569096412916787089624020692953662408) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 148843348321161444251063692117295429893481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (148843348321161444251063692117295429893481 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 148843348321161444251063692117295429893481 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (148843348321161444251063692117295429893481 : Int) * 1 * (170144794923223515748550427020448100000000 : Int) = (148843348321161444251063692117295429893481 : Int) * 42536198730805878937137606755112025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G028082P02LogArgument / pow2z (2 : Int)) = N3.frac (148843348321161444251063692117295429893481) (170144794923223515748550427020448100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (148843348321161444251063692117295429893481 : Int) * 3 ≤ (4 : Int) * 170144794923223515748550427020448100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 234049134729409730241010631729906110319557 rfl
  have hBridge42 : (q11EdgeS003G028082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (170144794923223515748550427020448100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170144794923223515748550427020448099999999 rfl
  have hInt45 : (2 : Int) * 170144794923223515748550427020448100000000 ≤ (148843348321161444251063692117295429893481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106240455117037301256090222310990089680443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G028082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G028082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G028082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 148843348321161444251063692117295429893481 : Int) - (Nat.log2 42536198730805878937137606755112025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G028082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G028082P02LogDown_exact : rdn (q11EdgeS003G028082P02LogArgument / pow2z q11EdgeS003G028082P02LogK) = q11EdgeS003G028082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G028082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G028082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G028082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P02LogArgument = N3.frac (148843348321161444251063692117295429893481) (42536198730805878937137606755112025000000) := rfl
  have hInt10 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (170144794923223515748550427020448100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148843348321161444251063692117295429893481 : Int) * 1 * (170144794923223515748550427020448100000000 : Int) = (148843348321161444251063692117295429893481 : Int) * 42536198730805878937137606755112025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P02LogArgument / pow2z q11EdgeS003G028082P02LogK) = N3.frac (148843348321161444251063692117295429893481) (170144794923223515748550427020448100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (170144794923223515748550427020448100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (961857177412 : Int) * 170144794923223515748550427020448100000000 ≤ (148843348321161444251063692117295429893481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35018289094273274904491371428667400928256 rfl
  have hInt18 : (148843348321161444251063692117295429893481 : Int) * 1099511627776 < ((961857177412 : Int)+1) * 170144794923223515748550427020448100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135126505828950240844059055591780699071743 rfl
  have hBridge19 : (rdn (q11EdgeS003G028082P02LogArgument / pow2z q11EdgeS003G028082P02LogK)) = N3.frac (961857177412) 1099511627776 := root129_rdn_cert (961857177412 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G028082P02LogDown = N3.frac (240464294353) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (961857177412 : Int) * 274877906944 = (240464294353 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G028082P02LogArgument / pow2z q11EdgeS003G028082P02LogK)) = q11EdgeS003G028082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G028082P02LogUp_exact : rup (q11EdgeS003G028082P02LogArgument / pow2z q11EdgeS003G028082P02LogK) = q11EdgeS003G028082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G028082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G028082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G028082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P02LogArgument = N3.frac (148843348321161444251063692117295429893481) (42536198730805878937137606755112025000000) := rfl
  have hInt10 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (170144794923223515748550427020448100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148843348321161444251063692117295429893481 : Int) * 1 * (170144794923223515748550427020448100000000 : Int) = (148843348321161444251063692117295429893481 : Int) * 42536198730805878937137606755112025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P02LogArgument / pow2z q11EdgeS003G028082P02LogK) = N3.frac (148843348321161444251063692117295429893481) (170144794923223515748550427020448100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (170144794923223515748550427020448100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((961857177413 : Int)-1) * 170144794923223515748550427020448100000000 < (148843348321161444251063692117295429893481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35018289094273274904491371428667400928255 rfl
  have hInt18 : (148843348321161444251063692117295429893481 : Int) * 1099511627776 ≤ (961857177413 : Int) * 170144794923223515748550427020448100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135126505828950240844059055591780699071744 rfl
  have hBridge19 : (rup (q11EdgeS003G028082P02LogArgument / pow2z q11EdgeS003G028082P02LogK)) = N3.frac (961857177413) 1099511627776 := root129_rup_cert (961857177413 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G028082P02LogUp = N3.frac (961857177413) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (961857177413 : Int) * 1099511627776 = (961857177413 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G028082P02LogArgument / pow2z q11EdgeS003G028082P02LogK)) = q11EdgeS003G028082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G028082P02LogY_exact : logCoordinate q11EdgeS003G028082P02LogDown = q11EdgeS003G028082P02LogY := by
  have hBridge1 : q11EdgeS003G028082P02LogDown = N3.frac (240464294353) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((240464294353 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-34413612591 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G028082P02LogDown - (1 : Rat)) = N3.frac (-34413612591) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((240464294353 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (515342201297 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G028082P02LogDown + (1 : Rat)) = N3.frac (515342201297) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-34413612591 : Int) * 274877906944 * (515342201297 : Int) = (-34413612591 : Int) * 274877906944 * (515342201297 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G028082P02LogDown - (1 : Rat)) / (q11EdgeS003G028082P02LogDown + (1 : Rat))) = N3.frac (-34413612591) (515342201297) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G028082P02LogDown = ((q11EdgeS003G028082P02LogDown - (1 : Rat)) / (q11EdgeS003G028082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G028082P02LogDown = N3.frac (-34413612591) (515342201297) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G028082P02LogY = N3.frac (-34413612591) (515342201297) := rfl
  have hInt23 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-34413612591 : Int) * 515342201297 = (-34413612591 : Int) * 515342201297 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G028082P02LogDown = q11EdgeS003G028082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G028082P02LogH0 : Rat := ((72772379567077487166861263403164890313468001070782143606377369596323825039388595809026937417867516694303742084087826964 : Rat) / 72664078738358359909914447535756120597309431096446994785325435541657283770522898638672650682742067889701222176122652695)
def q11EdgeS003G028082P02LogH1 : Rat := ((274342128537723846138170152691624633717461510825459615959192288437580402114071033909767650890647 : Rat) / 820823175557813414487794113109919257641978888617320614408403423933856635674035218957284046390565)
def q11EdgeS003G028082P02LogH2 : Rat := ((206705896197858115044645326606892269841076022989526703095353676629494944 : Rat) / 1030236515499996032046933851890760862451439912051455518908920152412043095)
def q11EdgeS003G028082P02LogH3 : Rat := ((111220960137156780062526170523212667123329234065 : Rat) / 775845986913036220690550308087214556027244716491)
def q11EdgeS003G028082P02LogH4 : Rat := ((2932012099398085256903828 : Rat) / 26292180859326129179738691)
def q11EdgeS003G028082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082P02LogP1 : Rat := ((1184296731563433733281 : Rat) / 265577584437637668482209)
def q11EdgeS003G028082P02LogP2 : Rat := ((1402558748391831818237085980620965047024961 : Rat) / 70531453355730565517322755280655868729749519681)
def q11EdgeS003G028082P02LogP3 : Rat := ((1661045741546146841192303666170941829284779742764776498623427041 : Rat) / 18731573009090836946307888216195652044571634764571918525616730043855329)
def q11EdgeS003G028082P02LogP4 : Rat := ((1967171042690461792979873934079166783488441618605152533843111515920272026076957051521 : Rat) / 4974685912471596451441176443090419743284720537074670390353960145053676579842637690650206341761)
def q11EdgeS003G028082P02LogP5 : Rat := ((2329714236284545870891827763430610045264111619025172215270279275178513636873849124545328573997775289370401 : Rat) / 1321165067970151998362080864286474919951080565389945359733189737121041523100416338884957285140764870721840403202230049)
def q11EdgeS003G028082P02LogP6 : Rat := ((2759072955508588850344435105488188767605402527825087664411861994214649590045933233726646085789364886630315546737626111450015681 : Rat) / 350871827394900351864369893579373807169139394140210063922019221235375743995456096523426857922322523184370467585504918097133246031629881698241)
theorem q11EdgeS003G028082P02LogH6_exact : hsum (q11EdgeS003G028082P02LogY ^ 2) 6 0 = q11EdgeS003G028082P02LogH6 := by
  have hBridge1 : q11EdgeS003G028082P02LogY = N3.frac (-34413612591) (515342201297) := rfl
  have hInt2 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34413612591 : Int) * (-34413612591 : Int) * (265577584437637668482209 : Int) = (1184296731563433733281 : Int) * 515342201297 * 515342201297 := rfl
  have hBridge6 : (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogY) = N3.frac (1184296731563433733281) (265577584437637668482209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P02LogY ^ 2) = (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogY) := pow_two q11EdgeS003G028082P02LogY
  have hBridge8 : (q11EdgeS003G028082P02LogY ^ 2) = N3.frac (1184296731563433733281) (265577584437637668482209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G028082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G028082P02LogH5_exact : hsum (q11EdgeS003G028082P02LogY ^ 2) 5 1 = q11EdgeS003G028082P02LogH5 := by
  have hBridge1 : q11EdgeS003G028082P02LogY = N3.frac (-34413612591) (515342201297) := rfl
  have hInt2 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34413612591 : Int) * (-34413612591 : Int) * (265577584437637668482209 : Int) = (1184296731563433733281 : Int) * 515342201297 * 515342201297 := rfl
  have hBridge6 : (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogY) = N3.frac (1184296731563433733281) (265577584437637668482209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P02LogY ^ 2) = (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogY) := pow_two q11EdgeS003G028082P02LogY
  have hBridge8 : (q11EdgeS003G028082P02LogY ^ 2) = N3.frac (1184296731563433733281) (265577584437637668482209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1184296731563433733281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 265577584437637668482209 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G028082P02LogY ^ 2) * q11EdgeS003G028082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082P02LogY ^ 2) * q11EdgeS003G028082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082P02LogY ^ 2) * q11EdgeS003G028082P02LogH6)) = q11EdgeS003G028082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P02LogY ^ 2) 5 0 q11EdgeS003G028082P02LogH6 q11EdgeS003G028082P02LogH5 q11EdgeS003G028082P02LogH6_exact hBridge32
theorem q11EdgeS003G028082P02LogH4_exact : hsum (q11EdgeS003G028082P02LogY ^ 2) 4 2 = q11EdgeS003G028082P02LogH4 := by
  have hBridge1 : q11EdgeS003G028082P02LogY = N3.frac (-34413612591) (515342201297) := rfl
  have hInt2 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34413612591 : Int) * (-34413612591 : Int) * (265577584437637668482209 : Int) = (1184296731563433733281 : Int) * 515342201297 * 515342201297 := rfl
  have hBridge6 : (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogY) = N3.frac (1184296731563433733281) (265577584437637668482209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P02LogY ^ 2) = (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogY) := pow_two q11EdgeS003G028082P02LogY
  have hBridge8 : (q11EdgeS003G028082P02LogY ^ 2) = N3.frac (1184296731563433733281) (265577584437637668482209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P02LogH4 = N3.frac (2932012099398085256903828) (26292180859326129179738691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2921353428814014353304299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1184296731563433733281 : Int) * (1 : Int) * (2921353428814014353304299 : Int) = (1184296731563433733281 : Int) * 265577584437637668482209 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G028082P02LogY ^ 2) * q11EdgeS003G028082P02LogH5) = N3.frac (1184296731563433733281) (2921353428814014353304299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2921353428814014353304299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26292180859326129179738691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2921353428814014353304299 + (1184296731563433733281 : Int) * 9) * (26292180859326129179738691 : Int) = (2932012099398085256903828 : Int) * 9 * 2921353428814014353304299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082P02LogY ^ 2) * q11EdgeS003G028082P02LogH5)) = N3.frac (2932012099398085256903828) (26292180859326129179738691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26292180859326129179738691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26292180859326129179738691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2932012099398085256903828 : Int) * 26292180859326129179738691 = (2932012099398085256903828 : Int) * 26292180859326129179738691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082P02LogY ^ 2) * q11EdgeS003G028082P02LogH5)) = q11EdgeS003G028082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P02LogY ^ 2) 4 1 q11EdgeS003G028082P02LogH5 q11EdgeS003G028082P02LogH4 q11EdgeS003G028082P02LogH5_exact hBridge32
theorem q11EdgeS003G028082P02LogH3_exact : hsum (q11EdgeS003G028082P02LogY ^ 2) 3 3 = q11EdgeS003G028082P02LogH3 := by
  have hBridge1 : q11EdgeS003G028082P02LogY = N3.frac (-34413612591) (515342201297) := rfl
  have hInt2 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34413612591 : Int) * (-34413612591 : Int) * (265577584437637668482209 : Int) = (1184296731563433733281 : Int) * 515342201297 * 515342201297 := rfl
  have hBridge6 : (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogY) = N3.frac (1184296731563433733281) (265577584437637668482209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P02LogY ^ 2) = (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogY) := pow_two q11EdgeS003G028082P02LogY
  have hBridge8 : (q11EdgeS003G028082P02LogY ^ 2) = N3.frac (1184296731563433733281) (265577584437637668482209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P02LogH3 = N3.frac (111220960137156780062526170523212667123329234065) (775845986913036220690550308087214556027244716491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P02LogH4 = N3.frac (2932012099398085256903828) (26292180859326129179738691) := rfl
  have hInt19 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26292180859326129179738691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (775845986913036220690550308087214556027244716491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1184296731563433733281 : Int) * (2932012099398085256903828 : Int) * (775845986913036220690550308087214556027244716491 : Int) = (385819149580177106733269367896301976579988852 : Int) * 265577584437637668482209 * 26292180859326129179738691 := rfl
  have hBridge23 : ((q11EdgeS003G028082P02LogY ^ 2) * q11EdgeS003G028082P02LogH4) = N3.frac (385819149580177106733269367896301976579988852) (775845986913036220690550308087214556027244716491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (775845986913036220690550308087214556027244716491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (775845986913036220690550308087214556027244716491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 775845986913036220690550308087214556027244716491 + (385819149580177106733269367896301976579988852 : Int) * 7) * (775845986913036220690550308087214556027244716491 : Int) = (111220960137156780062526170523212667123329234065 : Int) * 7 * 775845986913036220690550308087214556027244716491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082P02LogY ^ 2) * q11EdgeS003G028082P02LogH4)) = N3.frac (111220960137156780062526170523212667123329234065) (775845986913036220690550308087214556027244716491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (775845986913036220690550308087214556027244716491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (775845986913036220690550308087214556027244716491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (111220960137156780062526170523212667123329234065 : Int) * 775845986913036220690550308087214556027244716491 = (111220960137156780062526170523212667123329234065 : Int) * 775845986913036220690550308087214556027244716491 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082P02LogY ^ 2) * q11EdgeS003G028082P02LogH4)) = q11EdgeS003G028082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P02LogY ^ 2) 3 2 q11EdgeS003G028082P02LogH4 q11EdgeS003G028082P02LogH3 q11EdgeS003G028082P02LogH4_exact hBridge32
theorem q11EdgeS003G028082P02LogH2_exact : hsum (q11EdgeS003G028082P02LogY ^ 2) 2 4 = q11EdgeS003G028082P02LogH2 := by
  have hBridge1 : q11EdgeS003G028082P02LogY = N3.frac (-34413612591) (515342201297) := rfl
  have hInt2 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34413612591 : Int) * (-34413612591 : Int) * (265577584437637668482209 : Int) = (1184296731563433733281 : Int) * 515342201297 * 515342201297 := rfl
  have hBridge6 : (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogY) = N3.frac (1184296731563433733281) (265577584437637668482209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P02LogY ^ 2) = (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogY) := pow_two q11EdgeS003G028082P02LogY
  have hBridge8 : (q11EdgeS003G028082P02LogY ^ 2) = N3.frac (1184296731563433733281) (265577584437637668482209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P02LogH2 = N3.frac (206705896197858115044645326606892269841076022989526703095353676629494944) (1030236515499996032046933851890760862451439912051455518908920152412043095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P02LogH3 = N3.frac (111220960137156780062526170523212667123329234065) (775845986913036220690550308087214556027244716491) := rfl
  have hInt19 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (775845986913036220690550308087214556027244716491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (206047303099999206409386770378152172490287982410291103781784030482408619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1184296731563433733281 : Int) * (111220960137156780062526170523212667123329234065 : Int) * (206047303099999206409386770378152172490287982410291103781784030482408619 : Int) = (131718619571781727051711245748019470157608115847119862713929229417265 : Int) * 265577584437637668482209 * 775845986913036220690550308087214556027244716491 := rfl
  have hBridge23 : ((q11EdgeS003G028082P02LogY ^ 2) * q11EdgeS003G028082P02LogH3) = N3.frac (131718619571781727051711245748019470157608115847119862713929229417265) (206047303099999206409386770378152172490287982410291103781784030482408619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (206047303099999206409386770378152172490287982410291103781784030482408619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1030236515499996032046933851890760862451439912051455518908920152412043095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 206047303099999206409386770378152172490287982410291103781784030482408619 + (131718619571781727051711245748019470157608115847119862713929229417265 : Int) * 5) * (1030236515499996032046933851890760862451439912051455518908920152412043095 : Int) = (206705896197858115044645326606892269841076022989526703095353676629494944 : Int) * 5 * 206047303099999206409386770378152172490287982410291103781784030482408619 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082P02LogY ^ 2) * q11EdgeS003G028082P02LogH3)) = N3.frac (206705896197858115044645326606892269841076022989526703095353676629494944) (1030236515499996032046933851890760862451439912051455518908920152412043095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1030236515499996032046933851890760862451439912051455518908920152412043095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1030236515499996032046933851890760862451439912051455518908920152412043095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (206705896197858115044645326606892269841076022989526703095353676629494944 : Int) * 1030236515499996032046933851890760862451439912051455518908920152412043095 = (206705896197858115044645326606892269841076022989526703095353676629494944 : Int) * 1030236515499996032046933851890760862451439912051455518908920152412043095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082P02LogY ^ 2) * q11EdgeS003G028082P02LogH3)) = q11EdgeS003G028082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P02LogY ^ 2) 2 3 q11EdgeS003G028082P02LogH3 q11EdgeS003G028082P02LogH2 q11EdgeS003G028082P02LogH3_exact hBridge32
theorem q11EdgeS003G028082P02LogH1_exact : hsum (q11EdgeS003G028082P02LogY ^ 2) 1 5 = q11EdgeS003G028082P02LogH1 := by
  have hBridge1 : q11EdgeS003G028082P02LogY = N3.frac (-34413612591) (515342201297) := rfl
  have hInt2 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34413612591 : Int) * (-34413612591 : Int) * (265577584437637668482209 : Int) = (1184296731563433733281 : Int) * 515342201297 * 515342201297 := rfl
  have hBridge6 : (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogY) = N3.frac (1184296731563433733281) (265577584437637668482209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P02LogY ^ 2) = (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogY) := pow_two q11EdgeS003G028082P02LogY
  have hBridge8 : (q11EdgeS003G028082P02LogY ^ 2) = N3.frac (1184296731563433733281) (265577584437637668482209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P02LogH1 = N3.frac (274342128537723846138170152691624633717461510825459615959192288437580402114071033909767650890647) (820823175557813414487794113109919257641978888617320614408403423933856635674035218957284046390565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P02LogH2 = N3.frac (206705896197858115044645326606892269841076022989526703095353676629494944) (1030236515499996032046933851890760862451439912051455518908920152412043095) := rfl
  have hInt19 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1030236515499996032046933851890760862451439912051455518908920152412043095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (273607725185937804829264704369973085880659629539106871469467807977952211891345072985761348796855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1184296731563433733281 : Int) * (206705896197858115044645326606892269841076022989526703095353676629494944 : Int) * (273607725185937804829264704369973085880659629539106871469467807977952211891345072985761348796855 : Int) = (244801117262013769635149440550515945600627095450914829908160153209396740908653641335434031264 : Int) * 265577584437637668482209 * 1030236515499996032046933851890760862451439912051455518908920152412043095 := rfl
  have hBridge23 : ((q11EdgeS003G028082P02LogY ^ 2) * q11EdgeS003G028082P02LogH2) = N3.frac (244801117262013769635149440550515945600627095450914829908160153209396740908653641335434031264) (273607725185937804829264704369973085880659629539106871469467807977952211891345072985761348796855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (273607725185937804829264704369973085880659629539106871469467807977952211891345072985761348796855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (820823175557813414487794113109919257641978888617320614408403423933856635674035218957284046390565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 273607725185937804829264704369973085880659629539106871469467807977952211891345072985761348796855 + (244801117262013769635149440550515945600627095450914829908160153209396740908653641335434031264 : Int) * 3) * (820823175557813414487794113109919257641978888617320614408403423933856635674035218957284046390565 : Int) = (274342128537723846138170152691624633717461510825459615959192288437580402114071033909767650890647 : Int) * 3 * 273607725185937804829264704369973085880659629539106871469467807977952211891345072985761348796855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082P02LogY ^ 2) * q11EdgeS003G028082P02LogH2)) = N3.frac (274342128537723846138170152691624633717461510825459615959192288437580402114071033909767650890647) (820823175557813414487794113109919257641978888617320614408403423933856635674035218957284046390565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (820823175557813414487794113109919257641978888617320614408403423933856635674035218957284046390565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (820823175557813414487794113109919257641978888617320614408403423933856635674035218957284046390565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (274342128537723846138170152691624633717461510825459615959192288437580402114071033909767650890647 : Int) * 820823175557813414487794113109919257641978888617320614408403423933856635674035218957284046390565 = (274342128537723846138170152691624633717461510825459615959192288437580402114071033909767650890647 : Int) * 820823175557813414487794113109919257641978888617320614408403423933856635674035218957284046390565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082P02LogY ^ 2) * q11EdgeS003G028082P02LogH2)) = q11EdgeS003G028082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P02LogY ^ 2) 1 4 q11EdgeS003G028082P02LogH2 q11EdgeS003G028082P02LogH1 q11EdgeS003G028082P02LogH2_exact hBridge32
theorem q11EdgeS003G028082P02LogH0_exact : hsum (q11EdgeS003G028082P02LogY ^ 2) 0 6 = q11EdgeS003G028082P02LogH0 := by
  have hBridge1 : q11EdgeS003G028082P02LogY = N3.frac (-34413612591) (515342201297) := rfl
  have hInt2 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34413612591 : Int) * (-34413612591 : Int) * (265577584437637668482209 : Int) = (1184296731563433733281 : Int) * 515342201297 * 515342201297 := rfl
  have hBridge6 : (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogY) = N3.frac (1184296731563433733281) (265577584437637668482209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P02LogY ^ 2) = (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogY) := pow_two q11EdgeS003G028082P02LogY
  have hBridge8 : (q11EdgeS003G028082P02LogY ^ 2) = N3.frac (1184296731563433733281) (265577584437637668482209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P02LogH0 = N3.frac (72772379567077487166861263403164890313468001070782143606377369596323825039388595809026937417867516694303742084087826964) (72664078738358359909914447535756120597309431096446994785325435541657283770522898638672650682742067889701222176122652695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P02LogH1 = N3.frac (274342128537723846138170152691624633717461510825459615959192288437580402114071033909767650890647) (820823175557813414487794113109919257641978888617320614408403423933856635674035218957284046390565) := rfl
  have hInt19 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (820823175557813414487794113109919257641978888617320614408403423933856635674035218957284046390565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72664078738358359909914447535756120597309431096446994785325435541657283770522898638672650682742067889701222176122652695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1184296731563433733281 : Int) * (274342128537723846138170152691624633717461510825459615959192288437580402114071033909767650890647 : Int) * (72664078738358359909914447535756120597309431096446994785325435541657283770522898638672650682742067889701222176122652695 : Int) = (108300828719127256946815867408769716158569974335148821051934054666541268865697170354286735125448804602519907965174269 : Int) * 265577584437637668482209 * 820823175557813414487794113109919257641978888617320614408403423933856635674035218957284046390565 := rfl
  have hBridge23 : ((q11EdgeS003G028082P02LogY ^ 2) * q11EdgeS003G028082P02LogH1) = N3.frac (108300828719127256946815867408769716158569974335148821051934054666541268865697170354286735125448804602519907965174269) (72664078738358359909914447535756120597309431096446994785325435541657283770522898638672650682742067889701222176122652695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72664078738358359909914447535756120597309431096446994785325435541657283770522898638672650682742067889701222176122652695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72664078738358359909914447535756120597309431096446994785325435541657283770522898638672650682742067889701222176122652695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72664078738358359909914447535756120597309431096446994785325435541657283770522898638672650682742067889701222176122652695 + (108300828719127256946815867408769716158569974335148821051934054666541268865697170354286735125448804602519907965174269 : Int) * 1) * (72664078738358359909914447535756120597309431096446994785325435541657283770522898638672650682742067889701222176122652695 : Int) = (72772379567077487166861263403164890313468001070782143606377369596323825039388595809026937417867516694303742084087826964 : Int) * 1 * 72664078738358359909914447535756120597309431096446994785325435541657283770522898638672650682742067889701222176122652695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082P02LogY ^ 2) * q11EdgeS003G028082P02LogH1)) = N3.frac (72772379567077487166861263403164890313468001070782143606377369596323825039388595809026937417867516694303742084087826964) (72664078738358359909914447535756120597309431096446994785325435541657283770522898638672650682742067889701222176122652695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72664078738358359909914447535756120597309431096446994785325435541657283770522898638672650682742067889701222176122652695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72664078738358359909914447535756120597309431096446994785325435541657283770522898638672650682742067889701222176122652695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72772379567077487166861263403164890313468001070782143606377369596323825039388595809026937417867516694303742084087826964 : Int) * 72664078738358359909914447535756120597309431096446994785325435541657283770522898638672650682742067889701222176122652695 = (72772379567077487166861263403164890313468001070782143606377369596323825039388595809026937417867516694303742084087826964 : Int) * 72664078738358359909914447535756120597309431096446994785325435541657283770522898638672650682742067889701222176122652695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082P02LogY ^ 2) * q11EdgeS003G028082P02LogH1)) = q11EdgeS003G028082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P02LogY ^ 2) 0 5 q11EdgeS003G028082P02LogH1 q11EdgeS003G028082P02LogH0 q11EdgeS003G028082P02LogH1_exact hBridge32
theorem q11EdgeS003G028082P02LogP0_exact : (q11EdgeS003G028082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G028082P02LogP0 := by
  have hBridge1 : q11EdgeS003G028082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G028082P02LogP1_exact : (q11EdgeS003G028082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G028082P02LogP1 := by
  have hBridge1 : q11EdgeS003G028082P02LogP1 = N3.frac (1184296731563433733281) (265577584437637668482209) := rfl
  have hBridge2 : q11EdgeS003G028082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082P02LogY = N3.frac (-34413612591) (515342201297) := rfl
  have hInt4 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34413612591 : Int) * (-34413612591 : Int) * (265577584437637668482209 : Int) = (1184296731563433733281 : Int) * 515342201297 * 515342201297 := rfl
  have hBridge8 : (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogY) = N3.frac (1184296731563433733281) (265577584437637668482209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P02LogY ^ 2) = (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogY) := pow_two q11EdgeS003G028082P02LogY
  have hBridge10 : (q11EdgeS003G028082P02LogY ^ 2) = N3.frac (1184296731563433733281) (265577584437637668482209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1184296731563433733281 : Int) * (265577584437637668482209 : Int) = (1184296731563433733281 : Int) * 1 * 265577584437637668482209 := rfl
  have hBridge15 : (q11EdgeS003G028082P02LogP0 * (q11EdgeS003G028082P02LogY ^ 2)) = N3.frac (1184296731563433733281) (265577584437637668482209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1184296731563433733281 : Int) * 265577584437637668482209 = (1184296731563433733281 : Int) * 265577584437637668482209 := rfl
  have hBridge19 : (q11EdgeS003G028082P02LogP0 * (q11EdgeS003G028082P02LogY ^ 2)) = q11EdgeS003G028082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P02LogY ^ 2) 0 q11EdgeS003G028082P02LogP0 q11EdgeS003G028082P02LogP1 q11EdgeS003G028082P02LogP0_exact hBridge19
theorem q11EdgeS003G028082P02LogP2_exact : (q11EdgeS003G028082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G028082P02LogP2 := by
  have hBridge1 : q11EdgeS003G028082P02LogP2 = N3.frac (1402558748391831818237085980620965047024961) (70531453355730565517322755280655868729749519681) := rfl
  have hBridge2 : q11EdgeS003G028082P02LogP1 = N3.frac (1184296731563433733281) (265577584437637668482209) := rfl
  have hBridge3 : q11EdgeS003G028082P02LogY = N3.frac (-34413612591) (515342201297) := rfl
  have hInt4 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34413612591 : Int) * (-34413612591 : Int) * (265577584437637668482209 : Int) = (1184296731563433733281 : Int) * 515342201297 * 515342201297 := rfl
  have hBridge8 : (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogY) = N3.frac (1184296731563433733281) (265577584437637668482209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P02LogY ^ 2) = (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogY) := pow_two q11EdgeS003G028082P02LogY
  have hBridge10 : (q11EdgeS003G028082P02LogY ^ 2) = N3.frac (1184296731563433733281) (265577584437637668482209) := hBridge9.trans hBridge8
  have hInt11 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (70531453355730565517322755280655868729749519681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1184296731563433733281 : Int) * (1184296731563433733281 : Int) * (70531453355730565517322755280655868729749519681 : Int) = (1402558748391831818237085980620965047024961 : Int) * 265577584437637668482209 * 265577584437637668482209 := rfl
  have hBridge15 : (q11EdgeS003G028082P02LogP1 * (q11EdgeS003G028082P02LogY ^ 2)) = N3.frac (1402558748391831818237085980620965047024961) (70531453355730565517322755280655868729749519681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (70531453355730565517322755280655868729749519681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (70531453355730565517322755280655868729749519681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1402558748391831818237085980620965047024961 : Int) * 70531453355730565517322755280655868729749519681 = (1402558748391831818237085980620965047024961 : Int) * 70531453355730565517322755280655868729749519681 := rfl
  have hBridge19 : (q11EdgeS003G028082P02LogP1 * (q11EdgeS003G028082P02LogY ^ 2)) = q11EdgeS003G028082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P02LogY ^ 2) 1 q11EdgeS003G028082P02LogP1 q11EdgeS003G028082P02LogP2 q11EdgeS003G028082P02LogP1_exact hBridge19
theorem q11EdgeS003G028082P02LogP3_exact : (q11EdgeS003G028082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G028082P02LogP3 := by
  have hBridge1 : q11EdgeS003G028082P02LogP3 = N3.frac (1661045741546146841192303666170941829284779742764776498623427041) (18731573009090836946307888216195652044571634764571918525616730043855329) := rfl
  have hBridge2 : q11EdgeS003G028082P02LogP2 = N3.frac (1402558748391831818237085980620965047024961) (70531453355730565517322755280655868729749519681) := rfl
  have hBridge3 : q11EdgeS003G028082P02LogY = N3.frac (-34413612591) (515342201297) := rfl
  have hInt4 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34413612591 : Int) * (-34413612591 : Int) * (265577584437637668482209 : Int) = (1184296731563433733281 : Int) * 515342201297 * 515342201297 := rfl
  have hBridge8 : (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogY) = N3.frac (1184296731563433733281) (265577584437637668482209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P02LogY ^ 2) = (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogY) := pow_two q11EdgeS003G028082P02LogY
  have hBridge10 : (q11EdgeS003G028082P02LogY ^ 2) = N3.frac (1184296731563433733281) (265577584437637668482209) := hBridge9.trans hBridge8
  have hInt11 : (70531453355730565517322755280655868729749519681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18731573009090836946307888216195652044571634764571918525616730043855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1402558748391831818237085980620965047024961 : Int) * (1184296731563433733281 : Int) * (18731573009090836946307888216195652044571634764571918525616730043855329 : Int) = (1661045741546146841192303666170941829284779742764776498623427041 : Int) * 70531453355730565517322755280655868729749519681 * 265577584437637668482209 := rfl
  have hBridge15 : (q11EdgeS003G028082P02LogP2 * (q11EdgeS003G028082P02LogY ^ 2)) = N3.frac (1661045741546146841192303666170941829284779742764776498623427041) (18731573009090836946307888216195652044571634764571918525616730043855329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18731573009090836946307888216195652044571634764571918525616730043855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18731573009090836946307888216195652044571634764571918525616730043855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1661045741546146841192303666170941829284779742764776498623427041 : Int) * 18731573009090836946307888216195652044571634764571918525616730043855329 = (1661045741546146841192303666170941829284779742764776498623427041 : Int) * 18731573009090836946307888216195652044571634764571918525616730043855329 := rfl
  have hBridge19 : (q11EdgeS003G028082P02LogP2 * (q11EdgeS003G028082P02LogY ^ 2)) = q11EdgeS003G028082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P02LogY ^ 2) 2 q11EdgeS003G028082P02LogP2 q11EdgeS003G028082P02LogP3 q11EdgeS003G028082P02LogP2_exact hBridge19
theorem q11EdgeS003G028082P02LogP4_exact : (q11EdgeS003G028082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G028082P02LogP4 := by
  have hBridge1 : q11EdgeS003G028082P02LogP4 = N3.frac (1967171042690461792979873934079166783488441618605152533843111515920272026076957051521) (4974685912471596451441176443090419743284720537074670390353960145053676579842637690650206341761) := rfl
  have hBridge2 : q11EdgeS003G028082P02LogP3 = N3.frac (1661045741546146841192303666170941829284779742764776498623427041) (18731573009090836946307888216195652044571634764571918525616730043855329) := rfl
  have hBridge3 : q11EdgeS003G028082P02LogY = N3.frac (-34413612591) (515342201297) := rfl
  have hInt4 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34413612591 : Int) * (-34413612591 : Int) * (265577584437637668482209 : Int) = (1184296731563433733281 : Int) * 515342201297 * 515342201297 := rfl
  have hBridge8 : (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogY) = N3.frac (1184296731563433733281) (265577584437637668482209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P02LogY ^ 2) = (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogY) := pow_two q11EdgeS003G028082P02LogY
  have hBridge10 : (q11EdgeS003G028082P02LogY ^ 2) = N3.frac (1184296731563433733281) (265577584437637668482209) := hBridge9.trans hBridge8
  have hInt11 : (18731573009090836946307888216195652044571634764571918525616730043855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4974685912471596451441176443090419743284720537074670390353960145053676579842637690650206341761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1661045741546146841192303666170941829284779742764776498623427041 : Int) * (1184296731563433733281 : Int) * (4974685912471596451441176443090419743284720537074670390353960145053676579842637690650206341761 : Int) = (1967171042690461792979873934079166783488441618605152533843111515920272026076957051521 : Int) * 18731573009090836946307888216195652044571634764571918525616730043855329 * 265577584437637668482209 := rfl
  have hBridge15 : (q11EdgeS003G028082P02LogP3 * (q11EdgeS003G028082P02LogY ^ 2)) = N3.frac (1967171042690461792979873934079166783488441618605152533843111515920272026076957051521) (4974685912471596451441176443090419743284720537074670390353960145053676579842637690650206341761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4974685912471596451441176443090419743284720537074670390353960145053676579842637690650206341761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4974685912471596451441176443090419743284720537074670390353960145053676579842637690650206341761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1967171042690461792979873934079166783488441618605152533843111515920272026076957051521 : Int) * 4974685912471596451441176443090419743284720537074670390353960145053676579842637690650206341761 = (1967171042690461792979873934079166783488441618605152533843111515920272026076957051521 : Int) * 4974685912471596451441176443090419743284720537074670390353960145053676579842637690650206341761 := rfl
  have hBridge19 : (q11EdgeS003G028082P02LogP3 * (q11EdgeS003G028082P02LogY ^ 2)) = q11EdgeS003G028082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P02LogY ^ 2) 3 q11EdgeS003G028082P02LogP3 q11EdgeS003G028082P02LogP4 q11EdgeS003G028082P02LogP3_exact hBridge19
theorem q11EdgeS003G028082P02LogP5_exact : (q11EdgeS003G028082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G028082P02LogP5 := by
  have hBridge1 : q11EdgeS003G028082P02LogP5 = N3.frac (2329714236284545870891827763430610045264111619025172215270279275178513636873849124545328573997775289370401) (1321165067970151998362080864286474919951080565389945359733189737121041523100416338884957285140764870721840403202230049) := rfl
  have hBridge2 : q11EdgeS003G028082P02LogP4 = N3.frac (1967171042690461792979873934079166783488441618605152533843111515920272026076957051521) (4974685912471596451441176443090419743284720537074670390353960145053676579842637690650206341761) := rfl
  have hBridge3 : q11EdgeS003G028082P02LogY = N3.frac (-34413612591) (515342201297) := rfl
  have hInt4 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34413612591 : Int) * (-34413612591 : Int) * (265577584437637668482209 : Int) = (1184296731563433733281 : Int) * 515342201297 * 515342201297 := rfl
  have hBridge8 : (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogY) = N3.frac (1184296731563433733281) (265577584437637668482209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P02LogY ^ 2) = (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogY) := pow_two q11EdgeS003G028082P02LogY
  have hBridge10 : (q11EdgeS003G028082P02LogY ^ 2) = N3.frac (1184296731563433733281) (265577584437637668482209) := hBridge9.trans hBridge8
  have hInt11 : (4974685912471596451441176443090419743284720537074670390353960145053676579842637690650206341761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1321165067970151998362080864286474919951080565389945359733189737121041523100416338884957285140764870721840403202230049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1967171042690461792979873934079166783488441618605152533843111515920272026076957051521 : Int) * (1184296731563433733281 : Int) * (1321165067970151998362080864286474919951080565389945359733189737121041523100416338884957285140764870721840403202230049 : Int) = (2329714236284545870891827763430610045264111619025172215270279275178513636873849124545328573997775289370401 : Int) * 4974685912471596451441176443090419743284720537074670390353960145053676579842637690650206341761 * 265577584437637668482209 := rfl
  have hBridge15 : (q11EdgeS003G028082P02LogP4 * (q11EdgeS003G028082P02LogY ^ 2)) = N3.frac (2329714236284545870891827763430610045264111619025172215270279275178513636873849124545328573997775289370401) (1321165067970151998362080864286474919951080565389945359733189737121041523100416338884957285140764870721840403202230049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1321165067970151998362080864286474919951080565389945359733189737121041523100416338884957285140764870721840403202230049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1321165067970151998362080864286474919951080565389945359733189737121041523100416338884957285140764870721840403202230049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2329714236284545870891827763430610045264111619025172215270279275178513636873849124545328573997775289370401 : Int) * 1321165067970151998362080864286474919951080565389945359733189737121041523100416338884957285140764870721840403202230049 = (2329714236284545870891827763430610045264111619025172215270279275178513636873849124545328573997775289370401 : Int) * 1321165067970151998362080864286474919951080565389945359733189737121041523100416338884957285140764870721840403202230049 := rfl
  have hBridge19 : (q11EdgeS003G028082P02LogP4 * (q11EdgeS003G028082P02LogY ^ 2)) = q11EdgeS003G028082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P02LogY ^ 2) 4 q11EdgeS003G028082P02LogP4 q11EdgeS003G028082P02LogP5 q11EdgeS003G028082P02LogP4_exact hBridge19
theorem q11EdgeS003G028082P02LogP6_exact : (q11EdgeS003G028082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G028082P02LogP6 := by
  have hBridge1 : q11EdgeS003G028082P02LogP6 = N3.frac (2759072955508588850344435105488188767605402527825087664411861994214649590045933233726646085789364886630315546737626111450015681) (350871827394900351864369893579373807169139394140210063922019221235375743995456096523426857922322523184370467585504918097133246031629881698241) := rfl
  have hBridge2 : q11EdgeS003G028082P02LogP5 = N3.frac (2329714236284545870891827763430610045264111619025172215270279275178513636873849124545328573997775289370401) (1321165067970151998362080864286474919951080565389945359733189737121041523100416338884957285140764870721840403202230049) := rfl
  have hBridge3 : q11EdgeS003G028082P02LogY = N3.frac (-34413612591) (515342201297) := rfl
  have hInt4 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34413612591 : Int) * (-34413612591 : Int) * (265577584437637668482209 : Int) = (1184296731563433733281 : Int) * 515342201297 * 515342201297 := rfl
  have hBridge8 : (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogY) = N3.frac (1184296731563433733281) (265577584437637668482209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P02LogY ^ 2) = (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogY) := pow_two q11EdgeS003G028082P02LogY
  have hBridge10 : (q11EdgeS003G028082P02LogY ^ 2) = N3.frac (1184296731563433733281) (265577584437637668482209) := hBridge9.trans hBridge8
  have hInt11 : (1321165067970151998362080864286474919951080565389945359733189737121041523100416338884957285140764870721840403202230049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (350871827394900351864369893579373807169139394140210063922019221235375743995456096523426857922322523184370467585504918097133246031629881698241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2329714236284545870891827763430610045264111619025172215270279275178513636873849124545328573997775289370401 : Int) * (1184296731563433733281 : Int) * (350871827394900351864369893579373807169139394140210063922019221235375743995456096523426857922322523184370467585504918097133246031629881698241 : Int) = (2759072955508588850344435105488188767605402527825087664411861994214649590045933233726646085789364886630315546737626111450015681 : Int) * 1321165067970151998362080864286474919951080565389945359733189737121041523100416338884957285140764870721840403202230049 * 265577584437637668482209 := rfl
  have hBridge15 : (q11EdgeS003G028082P02LogP5 * (q11EdgeS003G028082P02LogY ^ 2)) = N3.frac (2759072955508588850344435105488188767605402527825087664411861994214649590045933233726646085789364886630315546737626111450015681) (350871827394900351864369893579373807169139394140210063922019221235375743995456096523426857922322523184370467585504918097133246031629881698241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (350871827394900351864369893579373807169139394140210063922019221235375743995456096523426857922322523184370467585504918097133246031629881698241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (350871827394900351864369893579373807169139394140210063922019221235375743995456096523426857922322523184370467585504918097133246031629881698241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2759072955508588850344435105488188767605402527825087664411861994214649590045933233726646085789364886630315546737626111450015681 : Int) * 350871827394900351864369893579373807169139394140210063922019221235375743995456096523426857922322523184370467585504918097133246031629881698241 = (2759072955508588850344435105488188767605402527825087664411861994214649590045933233726646085789364886630315546737626111450015681 : Int) * 350871827394900351864369893579373807169139394140210063922019221235375743995456096523426857922322523184370467585504918097133246031629881698241 := rfl
  have hBridge19 : (q11EdgeS003G028082P02LogP5 * (q11EdgeS003G028082P02LogY ^ 2)) = q11EdgeS003G028082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P02LogY ^ 2) 5 q11EdgeS003G028082P02LogP5 q11EdgeS003G028082P02LogP6 q11EdgeS003G028082P02LogP5_exact hBridge19
def q11EdgeS003G028082P02LogPositive : QI := ⟨((688590570479 : Rat) / 549755813888), ((43036910655 : Rat) / 34359738368)⟩
theorem q11EdgeS003G028082P02LogPositive_exact : logPos q11EdgeS003G028082P02LogArgument q11EdgeS003G028082P02LogK = q11EdgeS003G028082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G028082P02LogArgument q11EdgeS003G028082P02LogK q11EdgeS003G028082P02LogDown q11EdgeS003G028082P02LogUp q11EdgeS003G028082P02LogY q11EdgeS003G028082P02LogH0 q11EdgeS003G028082P02LogP6 q11EdgeS003G028082P02LogPositive
    q11EdgeS003G028082P02LogDown_exact q11EdgeS003G028082P02LogUp_exact q11EdgeS003G028082P02LogY_exact q11EdgeS003G028082P02LogH0_exact q11EdgeS003G028082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P02LogDown = N3.frac (240464294353) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G028082P02LogUp = N3.frac (961857177413) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G028082P02LogY = N3.frac (-34413612591) (515342201297) := rfl
  have hBridge7 : q11EdgeS003G028082P02LogH0 = N3.frac (72772379567077487166861263403164890313468001070782143606377369596323825039388595809026937417867516694303742084087826964) (72664078738358359909914447535756120597309431096446994785325435541657283770522898638672650682742067889701222176122652695) := rfl
  have hBridge8 : q11EdgeS003G028082P02LogP6 = N3.frac (2759072955508588850344435105488188767605402527825087664411861994214649590045933233726646085789364886630315546737626111450015681) (350871827394900351864369893579373807169139394140210063922019221235375743995456096523426857922322523184370467585504918097133246031629881698241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (240464294353 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240464294352 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G028082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (515342201297 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 515342201296 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-34413612591 : Int) * 1 < (0 : Int) * 515342201297 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34413612590 rfl
  have hBridge16 : q11EdgeS003G028082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G028082P02LogY) = N3.frac (34413612591) (515342201297) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-34413612591) (515342201297))
  have hInt18 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (72664078738358359909914447535756120597309431096446994785325435541657283770522898638672650682742067889701222176122652695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37446866292244131708017906008020176305958444716701738608149889904562946161855062785198768417034227234344447231874320472108309545415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-34413612591 : Int) * (72772379567077487166861263403164890313468001070782143606377369596323825039388595809026937417867516694303742084087826964 : Int) * (37446866292244131708017906008020176305958444716701738608149889904562946161855062785198768417034227234344447231874320472108309545415 : Int) = (-2504360477746608941438137692201322778540696338525069859430398394237510172688784451675339244981694600880993956563381422758139703724 : Int) * 515342201297 * 72664078738358359909914447535756120597309431096446994785325435541657283770522898638672650682742067889701222176122652695 := rfl
  have hBridge22 : (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogH0) = N3.frac (-2504360477746608941438137692201322778540696338525069859430398394237510172688784451675339244981694600880993956563381422758139703724) (37446866292244131708017906008020176305958444716701738608149889904562946161855062785198768417034227234344447231874320472108309545415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37446866292244131708017906008020176305958444716701738608149889904562946161855062785198768417034227234344447231874320472108309545415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37446866292244131708017906008020176305958444716701738608149889904562946161855062785198768417034227234344447231874320472108309545415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2504360477746608941438137692201322778540696338525069859430398394237510172688784451675339244981694600880993956563381422758139703724 : Int) * (37446866292244131708017906008020176305958444716701738608149889904562946161855062785198768417034227234344447231874320472108309545415 : Int) = (-5008720955493217882876275384402645557081392677050139718860796788475020345377568903350678489963389201761987913126762845516279407448 : Int) * 1 * 37446866292244131708017906008020176305958444716701738608149889904562946161855062785198768417034227234344447231874320472108309545415 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogH0)) = N3.frac (-5008720955493217882876275384402645557081392677050139718860796788475020345377568903350678489963389201761987913126762845516279407448) (37446866292244131708017906008020176305958444716701738608149889904562946161855062785198768417034227234344447231874320472108309545415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (350871827394900351864369893579373807169139394140210063922019221235375743995456096523426857922322523184370467585504918097133246031629881698241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (180819059902788976241744238939048124381367895381256757003566466820584183679537474747901705691661752932636794950671289061396339475063232923135209632818577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34413612591 : Int) * (2759072955508588850344435105488188767605402527825087664411861994214649590045933233726646085789364886630315546737626111450015681 : Int) * (180819059902788976241744238939048124381367895381256757003566466820584183679537474747901705691661752932636794950671289061396339475063232923135209632818577 : Int) = (94949667801177956068855466633010746174650053351184664693682836533859634288657716200520653590121753636434314661513018922446628906809039471 : Int) * 515342201297 * 350871827394900351864369893579373807169139394140210063922019221235375743995456096523426857922322523184370467585504918097133246031629881698241 := rfl
  have hBridge32 : ((-q11EdgeS003G028082P02LogY) * q11EdgeS003G028082P02LogP6) = N3.frac (94949667801177956068855466633010746174650053351184664693682836533859634288657716200520653590121753636434314661513018922446628906809039471) (180819059902788976241744238939048124381367895381256757003566466820584183679537474747901705691661752932636794950671289061396339475063232923135209632818577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (515342201297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-34413612591 : Int) * (-34413612591 : Int) * (265577584437637668482209 : Int) = (1184296731563433733281 : Int) * 515342201297 * 515342201297 := rfl
  have hBridge37 : (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogY) = N3.frac (1184296731563433733281) (265577584437637668482209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G028082P02LogY ^ 2) = (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogY) := pow_two q11EdgeS003G028082P02LogY
  have hBridge39 : (q11EdgeS003G028082P02LogY ^ 2) = N3.frac (1184296731563433733281) (265577584437637668482209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 265577584437637668482209 - (1184296731563433733281 : Int) * 1) * (265577584437637668482209 : Int) = (264393287706074234748928 : Int) * 1 * 265577584437637668482209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G028082P02LogY ^ 2)) = N3.frac (264393287706074234748928) (265577584437637668482209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (180819059902788976241744238939048124381367895381256757003566466820584183679537474747901705691661752932636794950671289061396339475063232923135209632818577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (265577584437637668482209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (180012728969021746359736009810348554374020891574648173797616864719330418145636184178720889969425118897953190420683755746805584887514758890071207060701184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (264393287706074234748928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (94949667801177956068855466633010746174650053351184664693682836533859634288657716200520653590121753636434314661513018922446628906809039471 : Int) * 265577584437637668482209 * (180012728969021746359736009810348554374020891574648173797616864719330418145636184178720889969425118897953190420683755746805584887514758890071207060701184 : Int) = (94949667801177956068855466633010746174650053351184664693682836533859634288657716200520653590121753636434314661513018922446628906809039471 : Int) * 180819059902788976241744238939048124381367895381256757003566466820584183679537474747901705691661752932636794950671289061396339475063232923135209632818577 * (264393287706074234748928 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G028082P02LogY) * q11EdgeS003G028082P02LogP6) / ((1 : Rat) - (q11EdgeS003G028082P02LogY ^ 2))) = N3.frac (94949667801177956068855466633010746174650053351184664693682836533859634288657716200520653590121753636434314661513018922446628906809039471) (180012728969021746359736009810348554374020891574648173797616864719330418145636184178720889969425118897953190420683755746805584887514758890071207060701184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (180012728969021746359736009810348554374020891574648173797616864719330418145636184178720889969425118897953190420683755746805584887514758890071207060701184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (90006364484510873179868004905174277187010445787324086898808432359665209072818092089360444984712559448976595210341877873402792443757379445035603530350592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (94949667801177956068855466633010746174650053351184664693682836533859634288657716200520653590121753636434314661513018922446628906809039471 : Int) * (90006364484510873179868004905174277187010445787324086898808432359665209072818092089360444984712559448976595210341877873402792443757379445035603530350592 : Int) = (94949667801177956068855466633010746174650053351184664693682836533859634288657716200520653590121753636434314661513018922446628906809039471 : Int) * 1 * 180012728969021746359736009810348554374020891574648173797616864719330418145636184178720889969425118897953190420683755746805584887514758890071207060701184 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G028082P02LogY) * q11EdgeS003G028082P02LogP6) / ((1 : Rat) - (q11EdgeS003G028082P02LogY ^ 2)))) = N3.frac (94949667801177956068855466633010746174650053351184664693682836533859634288657716200520653590121753636434314661513018922446628906809039471) (90006364484510873179868004905174277187010445787324086898808432359665209072818092089360444984712559448976595210341877873402792443757379445035603530350592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G028082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G028082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G028082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G028082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((961857177413 : Int) * 274877906944 - (240464294353 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G028082P02LogUp - q11EdgeS003G028082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (961857177412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (240464294353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (961857177412 : Int) = (1 : Int) * 1099511627776 * (240464294353 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G028082P02LogUp - q11EdgeS003G028082P02LogDown) / q11EdgeS003G028082P02LogDown) = N3.frac (1) (961857177412) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (37446866292244131708017906008020176305958444716701738608149889904562946161855062785198768417034227234344447231874320472108309545415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (90006364484510873179868004905174277187010445787324086898808432359665209072818092089360444984712559448976595210341877873402792443757379445035603530350592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4950350046648098024892740269784585245285574518302824779434463779781586499004995064914824474159190769693712736568803283037153584406655869476958194169282560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5008720955493217882876275384402645557081392677050139718860796788475020345377568903350678489963389201761987913126762845516279407448 : Int) * 90006364484510873179868004905174277187010445787324086898808432359665209072818092089360444984712559448976595210341877873402792443757379445035603530350592 - (94949667801177956068855466633010746174650053351184664693682836533859634288657716200520653590121753636434314661513018922446628906809039471 : Int) * 37446866292244131708017906008020176305958444716701738608149889904562946161855062785198768417034227234344447231874320472108309545415) * (4950350046648098024892740269784585245285574518302824779434463779781586499004995064914824474159190769693712736568803283037153584406655869476958194169282560 : Int) = (-662136100312585921222545434688582052917970923992373628729985312541245068018704129340772696714440654907923374104011749172787397913719016107908173943778777 : Int) * 37446866292244131708017906008020176305958444716701738608149889904562946161855062785198768417034227234344447231874320472108309545415 * 90006364484510873179868004905174277187010445787324086898808432359665209072818092089360444984712559448976595210341877873402792443757379445035603530350592 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082P02LogY) * q11EdgeS003G028082P02LogP6) / ((1 : Rat) - (q11EdgeS003G028082P02LogY ^ 2))))) = N3.frac (-662136100312585921222545434688582052917970923992373628729985312541245068018704129340772696714440654907923374104011749172787397913719016107908173943778777) (4950350046648098024892740269784585245285574518302824779434463779781586499004995064914824474159190769693712736568803283037153584406655869476958194169282560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G028082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4950350046648098024892740269784585245285574518302824779434463779781586499004995064914824474159190769693712736568803283037153584406655869476958194169282560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (472102169670877268304132487276514553574140025930674055045553567865523004436969286433680007377547337502833627373581245712008818092980944583602733056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-662136100312585921222545434688582052917970923992373628729985312541245068018704129340772696714440654907923374104011749172787397913719016107908173943778777 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 4950350046648098024892740269784585245285574518302824779434463779781586499004995064914824474159190769693712736568803283037153584406655869476958194169282560) * (472102169670877268304132487276514553574140025930674055045553567865523004436969286433680007377547337502833627373581245712008818092980944583602733056000000000000000000000 : Int) = (591326356403852448711305548742760746456501856070274053900110980667627480153143476744412021704386714281955176635974762272469236093740534292599317070571095003752381961079 : Int) * 4950350046648098024892740269784585245285574518302824779434463779781586499004995064914824474159190769693712736568803283037153584406655869476958194169282560 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082P02LogY) * q11EdgeS003G028082P02LogP6) / ((1 : Rat) - (q11EdgeS003G028082P02LogY ^ 2))))) + ((q11EdgeS003G028082P02LogK : Rat) * L2.lo)) = N3.frac (591326356403852448711305548742760746456501856070274053900110980667627480153143476744412021704386714281955176635974762272469236093740534292599317070571095003752381961079) (472102169670877268304132487276514553574140025930674055045553567865523004436969286433680007377547337502833627373581245712008818092980944583602733056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (37446866292244131708017906008020176305958444716701738608149889904562946161855062785198768417034227234344447231874320472108309545415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (90006364484510873179868004905174277187010445787324086898808432359665209072818092089360444984712559448976595210341877873402792443757379445035603530350592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4950350046648098024892740269784585245285574518302824779434463779781586499004995064914824474159190769693712736568803283037153584406655869476958194169282560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5008720955493217882876275384402645557081392677050139718860796788475020345377568903350678489963389201761987913126762845516279407448 : Int) * 90006364484510873179868004905174277187010445787324086898808432359665209072818092089360444984712559448976595210341877873402792443757379445035603530350592 + (94949667801177956068855466633010746174650053351184664693682836533859634288657716200520653590121753636434314661513018922446628906809039471 : Int) * 37446866292244131708017906008020176305958444716701738608149889904562946161855062785198768417034227234344447231874320472108309545415) * (4950350046648098024892740269784585245285574518302824779434463779781586499004995064914824474159190769693712736568803283037153584406655869476958194169282560 : Int) = (-662136100312575476759087305113414478816641292810294417224116682228128762906685404781000944365658597636028460711111741398174631481637546978728424949436967 : Int) * 37446866292244131708017906008020176305958444716701738608149889904562946161855062785198768417034227234344447231874320472108309545415 * 90006364484510873179868004905174277187010445787324086898808432359665209072818092089360444984712559448976595210341877873402792443757379445035603530350592 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082P02LogY) * q11EdgeS003G028082P02LogP6) / ((1 : Rat) - (q11EdgeS003G028082P02LogY ^ 2))))) = N3.frac (-662136100312575476759087305113414478816641292810294417224116682228128762906685404781000944365658597636028460711111741398174631481637546978728424949436967) (4950350046648098024892740269784585245285574518302824779434463779781586499004995064914824474159190769693712736568803283037153584406655869476958194169282560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4950350046648098024892740269784585245285574518302824779434463779781586499004995064914824474159190769693712736568803283037153584406655869476958194169282560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (961857177412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4950350046648098024892740269784585245285574518302824779434463779781586499004995064914824474159190769693712736568803283037153584406655869476958194169282560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-662136100312575476759087305113414478816641292810294417224116682228128762906685404781000944365658597636028460711111741398174631481637546978728424949436967 : Int) * 961857177412 + (1 : Int) * 4950350046648098024892740269784585245285574518302824779434463779781586499004995064914824474159190769693712736568803283037153584406655869476958194169282560) * (4950350046648098024892740269784585245285574518302824779434463779781586499004995064914824474159190769693712736568803283037153584406655869476958194169282560 : Int) = (-662136100307428818645075358741131165943462138540142557704332427754261744148090255502966505410316025373287990462019199674651497554919835949371559293506087 : Int) * 4950350046648098024892740269784585245285574518302824779434463779781586499004995064914824474159190769693712736568803283037153584406655869476958194169282560 * 961857177412 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082P02LogY) * q11EdgeS003G028082P02LogP6) / ((1 : Rat) - (q11EdgeS003G028082P02LogY ^ 2))))) + ((q11EdgeS003G028082P02LogUp - q11EdgeS003G028082P02LogDown) / q11EdgeS003G028082P02LogDown)) = N3.frac (-662136100307428818645075358741131165943462138540142557704332427754261744148090255502966505410316025373287990462019199674651497554919835949371559293506087) (4950350046648098024892740269784585245285574518302824779434463779781586499004995064914824474159190769693712736568803283037153584406655869476958194169282560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G028082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4950350046648098024892740269784585245285574518302824779434463779781586499004995064914824474159190769693712736568803283037153584406655869476958194169282560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (472102169670877268304132487276514553574140025930674055045553567865523004436969286433680007377547337502833627373581245712008818092980944583602733056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-662136100307428818645075358741131165943462138540142557704332427754261744148090255502966505410316025373287990462019199674651497554919835949371559293506087 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 4950350046648098024892740269784585245285574518302824779434463779781586499004995064914824474159190769693712736568803283037153584406655869476958194169282560) * (472102169670877268304132487276514553574140025930674055045553567865523004436969286433680007377547337502833627373581245712008818092980944583602733056000000000000000000000 : Int) = (591326356404344268339770321543277550486376110868381224149689841315171289417277197275624767781174149781572279505991902759903940476821664008004869154453045548009919458441 : Int) * 4950350046648098024892740269784585245285574518302824779434463779781586499004995064914824474159190769693712736568803283037153584406655869476958194169282560 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082P02LogY) * q11EdgeS003G028082P02LogP6) / ((1 : Rat) - (q11EdgeS003G028082P02LogY ^ 2))))) + ((q11EdgeS003G028082P02LogUp - q11EdgeS003G028082P02LogDown) / q11EdgeS003G028082P02LogDown)) + ((q11EdgeS003G028082P02LogK : Rat) * L2.hi)) = N3.frac (591326356404344268339770321543277550486376110868381224149689841315171289417277197275624767781174149781572279505991902759903940476821664008004869154453045548009919458441) (472102169670877268304132487276514553574140025930674055045553567865523004436969286433680007377547337502833627373581245712008818092980944583602733056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (472102169670877268304132487276514553574140025930674055045553567865523004436969286433680007377547337502833627373581245712008818092980944583602733056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1377181140958 : Int) * 472102169670877268304132487276514553574140025930674055045553567865523004436969286433680007377547337502833627373581245712008818092980944583602733056000000000000000000000 ≤ (591326356403852448711305548742760746456501856070274053900110980667627480153143476744412021704386714281955176635974762272469236093740534292599317070571095003752381961079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 364867812019648818389047703779001991730890712485426403166101969270459592185919737328778366133245782491773790482033424863335591649241654140386425862522318063270367330304 rfl
  have hInt115 : (591326356403852448711305548742760746456501856070274053900110980667627480153143476744412021704386714281955176635974762272469236093740534292599317070571095003752381961079 : Int) * 1099511627776 < ((1377181140958 : Int)+1) * 472102169670877268304132487276514553574140025930674055045553567865523004436969286433680007377547337502833627373581245712008818092980944583602733056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107234357651228449915084783497512561843249313445247651879451598595063412251049549104901641244301555011059836891547820848673226443739290443216307193477681936729632669695 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082P02LogY) * q11EdgeS003G028082P02LogP6) / ((1 : Rat) - (q11EdgeS003G028082P02LogY ^ 2))))) + ((q11EdgeS003G028082P02LogK : Rat) * L2.lo))) = N3.frac (1377181140958) 1099511627776 := root129_rdn_cert (1377181140958 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (472102169670877268304132487276514553574140025930674055045553567865523004436969286433680007377547337502833627373581245712008818092980944583602733056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1377181140960 : Int)-1) * 472102169670877268304132487276514553574140025930674055045553567865523004436969286433680007377547337502833627373581245712008818092980944583602733056000000000000000000000 < (591326356404344268339770321543277550486376110868381224149689841315171289417277197275624767781174149781572279505991902759903940476821664008004869154453045548009919458441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 433527042614261435855156549430725863818543691366365597180911541684272383553748305142609453684307046330727645468658069906221581210822905293776028749056501145120293257215 rfl
  have hInt119 : (591326356404344268339770321543277550486376110868381224149689841315171289417277197275624767781174149781572279505991902759903940476821664008004869154453045548009919458441 : Int) * 1099511627776 ≤ (1377181140960 : Int) * 472102169670877268304132487276514553574140025930674055045553567865523004436969286433680007377547337502833627373581245712008818092980944583602733056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38575127056615832448975937845788689755596334564308457864642026181250620883220981291070553693240291172105981904923175805787236882158039289826704306943498854879706742784 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082P02LogY) * q11EdgeS003G028082P02LogP6) / ((1 : Rat) - (q11EdgeS003G028082P02LogY ^ 2))))) + ((q11EdgeS003G028082P02LogUp - q11EdgeS003G028082P02LogDown) / q11EdgeS003G028082P02LogDown)) + ((q11EdgeS003G028082P02LogK : Rat) * L2.hi))) = N3.frac (1377181140960) 1099511627776 := root129_rup_cert (1377181140960 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G028082P02LogPositive.lo = N3.frac (688590570479) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G028082P02LogPositive.hi = N3.frac (43036910655) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1377181140958 : Int) * 549755813888 = (688590570479 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082P02LogY) * q11EdgeS003G028082P02LogP6) / ((1 : Rat) - (q11EdgeS003G028082P02LogY ^ 2))))) + ((q11EdgeS003G028082P02LogK : Rat) * L2.lo))) = q11EdgeS003G028082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1377181140960 : Int) * 34359738368 = (43036910655 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G028082P02LogY * q11EdgeS003G028082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082P02LogY) * q11EdgeS003G028082P02LogP6) / ((1 : Rat) - (q11EdgeS003G028082P02LogY ^ 2))))) + ((q11EdgeS003G028082P02LogUp - q11EdgeS003G028082P02LogDown) / q11EdgeS003G028082P02LogDown)) + ((q11EdgeS003G028082P02LogK : Rat) * L2.hi))) = q11EdgeS003G028082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G028082P02LogValue : QI := ⟨((688590570479 : Rat) / 549755813888), ((43036910655 : Rat) / 34359738368)⟩
theorem q11EdgeS003G028082P02LogValue_exact : logI q11EdgeS003G028082P02LogArgument = q11EdgeS003G028082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G028082P02LogArgument q11EdgeS003G028082P02LogK q11EdgeS003G028082P02LogPositive q11EdgeS003G028082P02LogValue q11EdgeS003G028082P02LogK_exact q11EdgeS003G028082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P02LogArgument = N3.frac (148843348321161444251063692117295429893481) (42536198730805878937137606755112025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42536198730805878937137606755112025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42536198730805878937137606755112024999999 rfl
  have hInt7 : (0 : Int) * 42536198730805878937137606755112025000000 < (148843348321161444251063692117295429893481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148843348321161444251063692117295429893480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G028082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082P02LogPositive.lo = N3.frac (688590570479) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G028082P02LogPositive.hi = N3.frac (43036910655) (34359738368) := rfl
  have hBridge11 : q11EdgeS003G028082P02LogValue.lo = N3.frac (688590570479) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G028082P02LogValue.hi = N3.frac (43036910655) (34359738368) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (688590570479 : Int) * 549755813888 = (688590570479 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G028082P02LogPositive.lo = q11EdgeS003G028082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (43036910655 : Int) * 34359738368 = (43036910655 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS003G028082P02LogPositive.hi = q11EdgeS003G028082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G028082P02AtanMagnitude : Rat := ((377220764070471144941 : Rat) / 80918746130000000000)
def q11EdgeS003G028082P02AtanReduced : Rat := ((80918746130000000000 : Rat) / 377220764070471144941)
def q11EdgeS003G028082P02AtanRatio : Rat := ((-53545779550471144941 : Rat) / 1589801802411884579764)
def q11EdgeS003G028082P02AtanDown : Rat := ((-37032419479 : Rat) / 1099511627776)
def q11EdgeS003G028082P02AtanUp : Rat := ((-18516209739 : Rat) / 549755813888)
def q11EdgeS003G028082P02AtanIndex : Nat := 1
theorem q11EdgeS003G028082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G028082P02AtanArgument = q11EdgeS003G028082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G028082P02AtanArgument = N3.frac (377220764070471144941) (80918746130000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt5 : (0 : Int) * 80918746130000000000 ≤ (377220764070471144941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 377220764070471144941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G028082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G028082P02AtanMagnitude = N3.frac (377220764070471144941) (80918746130000000000) := rfl
  have hInt8 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (377220764070471144941 : Int) * 80918746130000000000 = (377220764070471144941 : Int) * 80918746130000000000 := rfl
  have hBridge11 : q11EdgeS003G028082P02AtanArgument = q11EdgeS003G028082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G028082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G028082P02AtanMagnitude = q11EdgeS003G028082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G028082P02AtanMagnitude = N3.frac (377220764070471144941) (80918746130000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt5 : (1 : Int) * 80918746130000000000 < (377220764070471144941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296302017940471144940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G028082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (377220764070471144941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (377220764070471144941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 80918746130000000000 * (377220764070471144941 : Int) = (80918746130000000000 : Int) * 1 * (377220764070471144941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G028082P02AtanMagnitude) = N3.frac (80918746130000000000) (377220764070471144941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G028082P02AtanReduced = N3.frac (80918746130000000000) (377220764070471144941) := rfl
  have hInt14 : (377220764070471144941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (377220764070471144941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (80918746130000000000 : Int) * 377220764070471144941 = (80918746130000000000 : Int) * 377220764070471144941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G028082P02AtanMagnitude) = q11EdgeS003G028082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G028082P02AtanIndex_exact : atIdx q11EdgeS003G028082P02AtanReduced = q11EdgeS003G028082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G028082P02AtanReduced = N3.frac (80918746130000000000) (377220764070471144941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (377220764070471144941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377220764070471144940 rfl
  have hInt12 : (1 : Int) * 377220764070471144941 ≤ (80918746130000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 270129204969528855059 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G028082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (377220764070471144941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377220764070471144940 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (80918746130000000000 : Int) * 8 < (3 : Int) * 377220764070471144941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 484312323171413434822 rfl
  have hBridge25 : q11EdgeS003G028082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G028082P02AtanIndex]
theorem q11EdgeS003G028082P02AtanRatio_exact : (q11EdgeS003G028082P02AtanReduced - (q11EdgeS003G028082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G028082P02AtanReduced * ((q11EdgeS003G028082P02AtanIndex : Rat) / 4)) = q11EdgeS003G028082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G028082P02AtanReduced = N3.frac (80918746130000000000) (377220764070471144941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G028082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G028082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G028082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G028082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (377220764070471144941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1508883056281884579764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((80918746130000000000 : Int) * 4 - (1 : Int) * 377220764070471144941) * (1508883056281884579764 : Int) = (-53545779550471144941 : Int) * 377220764070471144941 * 4 := rfl
  have hBridge16 : (q11EdgeS003G028082P02AtanReduced - ((q11EdgeS003G028082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-53545779550471144941) (1508883056281884579764) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (377220764070471144941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (377220764070471144941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80918746130000000000 : Int) * (1 : Int) * (377220764070471144941 : Int) = (20229686532500000000 : Int) * 377220764070471144941 * 4 := rfl
  have hBridge22 : (q11EdgeS003G028082P02AtanReduced * ((q11EdgeS003G028082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (20229686532500000000) (377220764070471144941) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (377220764070471144941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (377220764070471144941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 377220764070471144941 + (20229686532500000000 : Int) * 1) * (377220764070471144941 : Int) = (397450450602971144941 : Int) * 1 * 377220764070471144941 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G028082P02AtanReduced * ((q11EdgeS003G028082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (397450450602971144941) (377220764070471144941) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1508883056281884579764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (377220764070471144941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1589801802411884579764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (397450450602971144941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-53545779550471144941 : Int) * 377220764070471144941 * (1589801802411884579764 : Int) = (-53545779550471144941 : Int) * 1508883056281884579764 * (397450450602971144941 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G028082P02AtanReduced - ((q11EdgeS003G028082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082P02AtanReduced * ((q11EdgeS003G028082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-53545779550471144941) (1589801802411884579764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G028082P02AtanRatio = N3.frac (-53545779550471144941) (1589801802411884579764) := rfl
  have hInt35 : (1589801802411884579764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1589801802411884579764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-53545779550471144941 : Int) * 1589801802411884579764 = (-53545779550471144941 : Int) * 1589801802411884579764 := rfl
  have hBridge38 : ((q11EdgeS003G028082P02AtanReduced - ((q11EdgeS003G028082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082P02AtanReduced * ((q11EdgeS003G028082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G028082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G028082P02AtanDown_exact : rdn q11EdgeS003G028082P02AtanRatio = q11EdgeS003G028082P02AtanDown := by
  have hBridge1 : q11EdgeS003G028082P02AtanRatio = N3.frac (-53545779550471144941) (1589801802411884579764) := rfl
  have hInt2 : 0 < (1589801802411884579764 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-37032419479 : Int) * 1589801802411884579764 ≤ (-53545779550471144941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1313801570954745341740 rfl
  have hInt4 : (-53545779550471144941 : Int) * 1099511627776 < ((-37032419479 : Int)+1) * 1589801802411884579764 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276000231457139238023 rfl
  have hBridge5 : (rdn q11EdgeS003G028082P02AtanRatio) = N3.frac (-37032419479) 1099511627776 := root129_rdn_cert (-37032419479 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082P02AtanDown = N3.frac (-37032419479) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-37032419479 : Int) * 1099511627776 = (-37032419479 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G028082P02AtanRatio) = q11EdgeS003G028082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G028082P02AtanUp_exact : rup q11EdgeS003G028082P02AtanRatio = q11EdgeS003G028082P02AtanUp := by
  have hBridge1 : q11EdgeS003G028082P02AtanRatio = N3.frac (-53545779550471144941) (1589801802411884579764) := rfl
  have hInt2 : 0 < (1589801802411884579764 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-37032419478 : Int)-1) * 1589801802411884579764 < (-53545779550471144941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1313801570954745341739 rfl
  have hInt4 : (-53545779550471144941 : Int) * 1099511627776 ≤ (-37032419478 : Int) * 1589801802411884579764 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 276000231457139238024 rfl
  have hBridge5 : (rup q11EdgeS003G028082P02AtanRatio) = N3.frac (-37032419478) 1099511627776 := root129_rup_cert (-37032419478 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082P02AtanUp = N3.frac (-18516209739) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-37032419478 : Int) * 549755813888 = (-18516209739 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G028082P02AtanRatio) = q11EdgeS003G028082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G028082P02AtanH0 : Rat := ((813101345029482755852784527586508168000722586008337467254256819759945312129964853097058369949305026355278265930368549509663 : Rat) / (315 * 2 ^ 400))
def q11EdgeS003G028082P02AtanH1 : Rat := ((224126109937886906544500890102211936887221553720674285426063326481537378876116621288154514860294097 : Rat) / (315 * 2 ^ 320))
def q11EdgeS003G028082P02AtanH2 : Rat := ((111221250929106512396846989593686135698135246449217435293335834604197561663 : Rat) / (315 * 2 ^ 240))
def q11EdgeS003G028082P02AtanH3 : Rat := ((13141920060613153864976575116066185495657338202045 : Rat) / (63 * 2 ^ 160))
def q11EdgeS003G028082P02AtanH4 : Rat := ((1207803764993518486734997 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G028082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082P02AtanP1 : Rat := ((1371400092468618631441 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G028082P02AtanP2 : Rat := ((1880738213622935732761806406877635793736481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G028082P02AtanP3 : Rat := ((2579244560071758684986399965973713385898686362766677486015299121 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G028082P02AtanP4 : Rat := ((3537176228181591443084619599797479992755140514457991590055120389842035022471270263361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G028082P02AtanP5 : Rat := ((4850883806406034180968755801034977923845739229966109539639775080517560718126590956935017981769071464933201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G028082P02AtanP6 : Rat := ((6652502500659759995773000881314748091041556819827769617089748621558176114815587791683155913849453624349314783252813675103372641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G028082P02AtanH6_exact : hsum (-q11EdgeS003G028082P02AtanDown ^ 2) 6 0 = q11EdgeS003G028082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G028082P02AtanDown = N3.frac (-37032419479) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37032419479 : Int) * (-37032419479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1371400092468618631441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanDown) = N3.frac (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P02AtanDown ^ 2) = (q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanDown) := pow_two q11EdgeS003G028082P02AtanDown
  have hBridge8 : (q11EdgeS003G028082P02AtanDown ^ 2) = N3.frac (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P02AtanDown ^ 2)) = N3.frac (-1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G028082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G028082P02AtanH5_exact : hsum (-q11EdgeS003G028082P02AtanDown ^ 2) 5 1 = q11EdgeS003G028082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G028082P02AtanDown = N3.frac (-37032419479) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37032419479 : Int) * (-37032419479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1371400092468618631441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanDown) = N3.frac (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P02AtanDown ^ 2) = (q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanDown) := pow_two q11EdgeS003G028082P02AtanDown
  have hBridge8 : (q11EdgeS003G028082P02AtanDown ^ 2) = N3.frac (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P02AtanDown ^ 2)) = N3.frac (-1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1371400092468618631441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P02AtanDown ^ 2)) * q11EdgeS003G028082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082P02AtanDown ^ 2)) * q11EdgeS003G028082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082P02AtanDown ^ 2)) * q11EdgeS003G028082P02AtanH6)) = q11EdgeS003G028082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P02AtanDown ^ 2) 5 0 q11EdgeS003G028082P02AtanH6 q11EdgeS003G028082P02AtanH5 q11EdgeS003G028082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e5e6d2afd508c94c : q11EdgeS003G028082P02AtanH4 = N3.frac (1207803764993518486734997) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G028082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P02AtanH4_exact : hsum (-q11EdgeS003G028082P02AtanDown ^ 2) 4 2 = q11EdgeS003G028082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G028082P02AtanDown = N3.frac (-37032419479) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37032419479 : Int) * (-37032419479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1371400092468618631441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanDown) = N3.frac (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P02AtanDown ^ 2) = (q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanDown) := pow_two q11EdgeS003G028082P02AtanDown
  have hBridge8 : (q11EdgeS003G028082P02AtanDown ^ 2) = N3.frac (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P02AtanDown ^ 2)) = N3.frac (-1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P02AtanH4 = N3.frac (1207803764993518486734997) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e5e6d2afd508c94c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1371400092468618631441 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-124672735678965330131 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P02AtanDown ^ 2)) * q11EdgeS003G028082P02AtanH5) = N3.frac (-124672735678965330131) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-124672735678965330131 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1207803764993518486734997 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082P02AtanDown ^ 2)) * q11EdgeS003G028082P02AtanH5)) = N3.frac (1207803764993518486734997) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1207803764993518486734997 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1207803764993518486734997 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082P02AtanDown ^ 2)) * q11EdgeS003G028082P02AtanH5)) = q11EdgeS003G028082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P02AtanDown ^ 2) 4 1 q11EdgeS003G028082P02AtanH5 q11EdgeS003G028082P02AtanH4 q11EdgeS003G028082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3707a41084cf58cd : q11EdgeS003G028082P02AtanH3 = N3.frac (13141920060613153864976575116066185495657338202045) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G028082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P02AtanH3_exact : hsum (-q11EdgeS003G028082P02AtanDown ^ 2) 3 3 = q11EdgeS003G028082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G028082P02AtanDown = N3.frac (-37032419479) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37032419479 : Int) * (-37032419479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1371400092468618631441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanDown) = N3.frac (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P02AtanDown ^ 2) = (q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanDown) := pow_two q11EdgeS003G028082P02AtanDown
  have hBridge8 : (q11EdgeS003G028082P02AtanDown ^ 2) = N3.frac (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P02AtanDown ^ 2)) = N3.frac (-1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P02AtanH3 = N3.frac (13141920060613153864976575116066185495657338202045) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3707a41084cf58cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P02AtanH4 = N3.frac (1207803764993518486734997) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e5e6d2afd508c94c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1371400092468618631441 : Int) * (1207803764993518486734997 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-1656382194996056979512625482908811606579240677 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P02AtanDown ^ 2)) * q11EdgeS003G028082P02AtanH4) = N3.frac (-1656382194996056979512625482908811606579240677) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-1656382194996056979512625482908811606579240677 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13141920060613153864976575116066185495657338202045 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082P02AtanDown ^ 2)) * q11EdgeS003G028082P02AtanH4)) = N3.frac (13141920060613153864976575116066185495657338202045) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13141920060613153864976575116066185495657338202045 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13141920060613153864976575116066185495657338202045 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082P02AtanDown ^ 2)) * q11EdgeS003G028082P02AtanH4)) = q11EdgeS003G028082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P02AtanDown ^ 2) 3 2 q11EdgeS003G028082P02AtanH4 q11EdgeS003G028082P02AtanH3 q11EdgeS003G028082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ed3682d550f30986 : q11EdgeS003G028082P02AtanH2 = N3.frac (111221250929106512396846989593686135698135246449217435293335834604197561663) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G028082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P02AtanH2_exact : hsum (-q11EdgeS003G028082P02AtanDown ^ 2) 2 4 = q11EdgeS003G028082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G028082P02AtanDown = N3.frac (-37032419479) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37032419479 : Int) * (-37032419479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1371400092468618631441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanDown) = N3.frac (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P02AtanDown ^ 2) = (q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanDown) := pow_two q11EdgeS003G028082P02AtanDown
  have hBridge8 : (q11EdgeS003G028082P02AtanDown ^ 2) = N3.frac (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P02AtanDown ^ 2)) = N3.frac (-1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P02AtanH2 = N3.frac (111221250929106512396846989593686135698135246449217435293335834604197561663) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ed3682d550f30986
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P02AtanH3 = N3.frac (13141920060613153864976575116066185495657338202045) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3707a41084cf58cd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-1371400092468618631441 : Int) * (13141920060613153864976575116066185495657338202045 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-18022830386340073380150590623546159799247810789311813665071215447496845 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P02AtanDown ^ 2)) * q11EdgeS003G028082P02AtanH3) = N3.frac (-18022830386340073380150590623546159799247810789311813665071215447496845) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-18022830386340073380150590623546159799247810789311813665071215447496845 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111221250929106512396846989593686135698135246449217435293335834604197561663 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082P02AtanDown ^ 2)) * q11EdgeS003G028082P02AtanH3)) = N3.frac (111221250929106512396846989593686135698135246449217435293335834604197561663) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111221250929106512396846989593686135698135246449217435293335834604197561663 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111221250929106512396846989593686135698135246449217435293335834604197561663 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082P02AtanDown ^ 2)) * q11EdgeS003G028082P02AtanH3)) = q11EdgeS003G028082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P02AtanDown ^ 2) 2 3 q11EdgeS003G028082P02AtanH3 q11EdgeS003G028082P02AtanH2 q11EdgeS003G028082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_285ebe3150316dac : q11EdgeS003G028082P02AtanH1 = N3.frac (224126109937886906544500890102211936887221553720674285426063326481537378876116621288154514860294097) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G028082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P02AtanH1_exact : hsum (-q11EdgeS003G028082P02AtanDown ^ 2) 1 5 = q11EdgeS003G028082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G028082P02AtanDown = N3.frac (-37032419479) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37032419479 : Int) * (-37032419479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1371400092468618631441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanDown) = N3.frac (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P02AtanDown ^ 2) = (q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanDown) := pow_two q11EdgeS003G028082P02AtanDown
  have hBridge8 : (q11EdgeS003G028082P02AtanDown ^ 2) = N3.frac (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P02AtanDown ^ 2)) = N3.frac (-1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P02AtanH1 = N3.frac (224126109937886906544500890102211936887221553720674285426063326481537378876116621288154514860294097) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_285ebe3150316dac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P02AtanH2 = N3.frac (111221250929106512396846989593686135698135246449217435293335834604197561663) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ed3682d550f30986
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1371400092468618631441 : Int) * (111221250929106512396846989593686135698135246449217435293335834604197561663 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-152528833808652106976389045591035146062421126774255418376042339795692330850636464256504268046383 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P02AtanDown ^ 2)) * q11EdgeS003G028082P02AtanH2) = N3.frac (-152528833808652106976389045591035146062421126774255418376042339795692330850636464256504268046383) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-152528833808652106976389045591035146062421126774255418376042339795692330850636464256504268046383 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224126109937886906544500890102211936887221553720674285426063326481537378876116621288154514860294097 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082P02AtanDown ^ 2)) * q11EdgeS003G028082P02AtanH2)) = N3.frac (224126109937886906544500890102211936887221553720674285426063326481537378876116621288154514860294097) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224126109937886906544500890102211936887221553720674285426063326481537378876116621288154514860294097 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224126109937886906544500890102211936887221553720674285426063326481537378876116621288154514860294097 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082P02AtanDown ^ 2)) * q11EdgeS003G028082P02AtanH2)) = q11EdgeS003G028082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P02AtanDown ^ 2) 1 4 q11EdgeS003G028082P02AtanH2 q11EdgeS003G028082P02AtanH1 q11EdgeS003G028082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_49b047e00cde6100 : q11EdgeS003G028082P02AtanH0 = N3.frac (813101345029482755852784527586508168000722586008337467254256819759945312129964853097058369949305026355278265930368549509663) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G028082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P02AtanH0_exact : hsum (-q11EdgeS003G028082P02AtanDown ^ 2) 0 6 = q11EdgeS003G028082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G028082P02AtanDown = N3.frac (-37032419479) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37032419479 : Int) * (-37032419479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1371400092468618631441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanDown) = N3.frac (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P02AtanDown ^ 2) = (q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanDown) := pow_two q11EdgeS003G028082P02AtanDown
  have hBridge8 : (q11EdgeS003G028082P02AtanDown ^ 2) = N3.frac (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P02AtanDown ^ 2)) = N3.frac (-1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P02AtanH0 = N3.frac (813101345029482755852784527586508168000722586008337467254256819759945312129964853097058369949305026355278265930368549509663) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_49b047e00cde6100
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P02AtanH1 = N3.frac (224126109937886906544500890102211936887221553720674285426063326481537378876116621288154514860294097) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_285ebe3150316dac
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1371400092468618631441 : Int) * (224126109937886906544500890102211936887221553720674285426063326481537378876116621288154514860294097 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-307366567893449888830011594440572413134738732867939287400877550358688805340123211279916333938390547031233241046910903777 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P02AtanDown ^ 2)) * q11EdgeS003G028082P02AtanH1) = N3.frac (-307366567893449888830011594440572413134738732867939287400877550358688805340123211279916333938390547031233241046910903777) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-307366567893449888830011594440572413134738732867939287400877550358688805340123211279916333938390547031233241046910903777 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (813101345029482755852784527586508168000722586008337467254256819759945312129964853097058369949305026355278265930368549509663 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082P02AtanDown ^ 2)) * q11EdgeS003G028082P02AtanH1)) = N3.frac (813101345029482755852784527586508168000722586008337467254256819759945312129964853097058369949305026355278265930368549509663) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (813101345029482755852784527586508168000722586008337467254256819759945312129964853097058369949305026355278265930368549509663 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (813101345029482755852784527586508168000722586008337467254256819759945312129964853097058369949305026355278265930368549509663 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082P02AtanDown ^ 2)) * q11EdgeS003G028082P02AtanH1)) = q11EdgeS003G028082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P02AtanDown ^ 2) 0 5 q11EdgeS003G028082P02AtanH1 q11EdgeS003G028082P02AtanH0 q11EdgeS003G028082P02AtanH1_exact hBridge33
theorem q11EdgeS003G028082P02AtanP0_exact : (q11EdgeS003G028082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G028082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G028082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_243d958980d93d4d : q11EdgeS003G028082P02AtanP1 = N3.frac (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G028082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P02AtanP1_exact : (q11EdgeS003G028082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G028082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G028082P02AtanP1 = N3.frac (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_243d958980d93d4d
  have hBridge2 : q11EdgeS003G028082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082P02AtanDown = N3.frac (-37032419479) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37032419479 : Int) * (-37032419479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1371400092468618631441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanDown) = N3.frac (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P02AtanDown ^ 2) = (q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanDown) := pow_two q11EdgeS003G028082P02AtanDown
  have hBridge10 : (q11EdgeS003G028082P02AtanDown ^ 2) = N3.frac (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1371400092468618631441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1371400092468618631441 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P02AtanP0 * (q11EdgeS003G028082P02AtanDown ^ 2)) = N3.frac (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1371400092468618631441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1371400092468618631441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P02AtanP0 * (q11EdgeS003G028082P02AtanDown ^ 2)) = q11EdgeS003G028082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P02AtanDown ^ 2) 0 q11EdgeS003G028082P02AtanP0 q11EdgeS003G028082P02AtanP1 q11EdgeS003G028082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_66f0a56a0d9647a7 : q11EdgeS003G028082P02AtanP2 = N3.frac (1880738213622935732761806406877635793736481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G028082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P02AtanP2_exact : (q11EdgeS003G028082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G028082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G028082P02AtanP2 = N3.frac (1880738213622935732761806406877635793736481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_66f0a56a0d9647a7
  have hBridge2 : q11EdgeS003G028082P02AtanP1 = N3.frac (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_243d958980d93d4d
  have hBridge3 : q11EdgeS003G028082P02AtanDown = N3.frac (-37032419479) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37032419479 : Int) * (-37032419479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1371400092468618631441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanDown) = N3.frac (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P02AtanDown ^ 2) = (q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanDown) := pow_two q11EdgeS003G028082P02AtanDown
  have hBridge10 : (q11EdgeS003G028082P02AtanDown ^ 2) = N3.frac (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1371400092468618631441 : Int) * (1371400092468618631441 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1880738213622935732761806406877635793736481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P02AtanP1 * (q11EdgeS003G028082P02AtanDown ^ 2)) = N3.frac (1880738213622935732761806406877635793736481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1880738213622935732761806406877635793736481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1880738213622935732761806406877635793736481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P02AtanP1 * (q11EdgeS003G028082P02AtanDown ^ 2)) = q11EdgeS003G028082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P02AtanDown ^ 2) 1 q11EdgeS003G028082P02AtanP1 q11EdgeS003G028082P02AtanP2 q11EdgeS003G028082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7d1333095fba405b : q11EdgeS003G028082P02AtanP3 = N3.frac (2579244560071758684986399965973713385898686362766677486015299121) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G028082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P02AtanP3_exact : (q11EdgeS003G028082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G028082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G028082P02AtanP3 = N3.frac (2579244560071758684986399965973713385898686362766677486015299121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7d1333095fba405b
  have hBridge2 : q11EdgeS003G028082P02AtanP2 = N3.frac (1880738213622935732761806406877635793736481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_66f0a56a0d9647a7
  have hBridge3 : q11EdgeS003G028082P02AtanDown = N3.frac (-37032419479) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37032419479 : Int) * (-37032419479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1371400092468618631441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanDown) = N3.frac (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P02AtanDown ^ 2) = (q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanDown) := pow_two q11EdgeS003G028082P02AtanDown
  have hBridge10 : (q11EdgeS003G028082P02AtanDown ^ 2) = N3.frac (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1880738213622935732761806406877635793736481 : Int) * (1371400092468618631441 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2579244560071758684986399965973713385898686362766677486015299121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P02AtanP2 * (q11EdgeS003G028082P02AtanDown ^ 2)) = N3.frac (2579244560071758684986399965973713385898686362766677486015299121) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2579244560071758684986399965973713385898686362766677486015299121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2579244560071758684986399965973713385898686362766677486015299121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P02AtanP2 * (q11EdgeS003G028082P02AtanDown ^ 2)) = q11EdgeS003G028082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P02AtanDown ^ 2) 2 q11EdgeS003G028082P02AtanP2 q11EdgeS003G028082P02AtanP3 q11EdgeS003G028082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_05f8e0c105a3102f : q11EdgeS003G028082P02AtanP4 = N3.frac (3537176228181591443084619599797479992755140514457991590055120389842035022471270263361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G028082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P02AtanP4_exact : (q11EdgeS003G028082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G028082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G028082P02AtanP4 = N3.frac (3537176228181591443084619599797479992755140514457991590055120389842035022471270263361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_05f8e0c105a3102f
  have hBridge2 : q11EdgeS003G028082P02AtanP3 = N3.frac (2579244560071758684986399965973713385898686362766677486015299121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7d1333095fba405b
  have hBridge3 : q11EdgeS003G028082P02AtanDown = N3.frac (-37032419479) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37032419479 : Int) * (-37032419479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1371400092468618631441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanDown) = N3.frac (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P02AtanDown ^ 2) = (q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanDown) := pow_two q11EdgeS003G028082P02AtanDown
  have hBridge10 : (q11EdgeS003G028082P02AtanDown ^ 2) = N3.frac (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2579244560071758684986399965973713385898686362766677486015299121 : Int) * (1371400092468618631441 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3537176228181591443084619599797479992755140514457991590055120389842035022471270263361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P02AtanP3 * (q11EdgeS003G028082P02AtanDown ^ 2)) = N3.frac (3537176228181591443084619599797479992755140514457991590055120389842035022471270263361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3537176228181591443084619599797479992755140514457991590055120389842035022471270263361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3537176228181591443084619599797479992755140514457991590055120389842035022471270263361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P02AtanP3 * (q11EdgeS003G028082P02AtanDown ^ 2)) = q11EdgeS003G028082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P02AtanDown ^ 2) 3 q11EdgeS003G028082P02AtanP3 q11EdgeS003G028082P02AtanP4 q11EdgeS003G028082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0eb2011057f4f870 : q11EdgeS003G028082P02AtanP5 = N3.frac (4850883806406034180968755801034977923845739229966109539639775080517560718126590956935017981769071464933201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G028082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P02AtanP5_exact : (q11EdgeS003G028082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G028082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G028082P02AtanP5 = N3.frac (4850883806406034180968755801034977923845739229966109539639775080517560718126590956935017981769071464933201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0eb2011057f4f870
  have hBridge2 : q11EdgeS003G028082P02AtanP4 = N3.frac (3537176228181591443084619599797479992755140514457991590055120389842035022471270263361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_05f8e0c105a3102f
  have hBridge3 : q11EdgeS003G028082P02AtanDown = N3.frac (-37032419479) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37032419479 : Int) * (-37032419479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1371400092468618631441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanDown) = N3.frac (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P02AtanDown ^ 2) = (q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanDown) := pow_two q11EdgeS003G028082P02AtanDown
  have hBridge10 : (q11EdgeS003G028082P02AtanDown ^ 2) = N3.frac (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3537176228181591443084619599797479992755140514457991590055120389842035022471270263361 : Int) * (1371400092468618631441 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4850883806406034180968755801034977923845739229966109539639775080517560718126590956935017981769071464933201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P02AtanP4 * (q11EdgeS003G028082P02AtanDown ^ 2)) = N3.frac (4850883806406034180968755801034977923845739229966109539639775080517560718126590956935017981769071464933201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4850883806406034180968755801034977923845739229966109539639775080517560718126590956935017981769071464933201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4850883806406034180968755801034977923845739229966109539639775080517560718126590956935017981769071464933201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P02AtanP4 * (q11EdgeS003G028082P02AtanDown ^ 2)) = q11EdgeS003G028082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P02AtanDown ^ 2) 4 q11EdgeS003G028082P02AtanP4 q11EdgeS003G028082P02AtanP5 q11EdgeS003G028082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_519914e92a099e7f : q11EdgeS003G028082P02AtanP6 = N3.frac (6652502500659759995773000881314748091041556819827769617089748621558176114815587791683155913849453624349314783252813675103372641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G028082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P02AtanP6_exact : (q11EdgeS003G028082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G028082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G028082P02AtanP6 = N3.frac (6652502500659759995773000881314748091041556819827769617089748621558176114815587791683155913849453624349314783252813675103372641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_519914e92a099e7f
  have hBridge2 : q11EdgeS003G028082P02AtanP5 = N3.frac (4850883806406034180968755801034977923845739229966109539639775080517560718126590956935017981769071464933201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0eb2011057f4f870
  have hBridge3 : q11EdgeS003G028082P02AtanDown = N3.frac (-37032419479) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37032419479 : Int) * (-37032419479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1371400092468618631441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanDown) = N3.frac (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P02AtanDown ^ 2) = (q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanDown) := pow_two q11EdgeS003G028082P02AtanDown
  have hBridge10 : (q11EdgeS003G028082P02AtanDown ^ 2) = N3.frac (1371400092468618631441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4850883806406034180968755801034977923845739229966109539639775080517560718126590956935017981769071464933201 : Int) * (1371400092468618631441 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6652502500659759995773000881314748091041556819827769617089748621558176114815587791683155913849453624349314783252813675103372641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P02AtanP5 * (q11EdgeS003G028082P02AtanDown ^ 2)) = N3.frac (6652502500659759995773000881314748091041556819827769617089748621558176114815587791683155913849453624349314783252813675103372641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6652502500659759995773000881314748091041556819827769617089748621558176114815587791683155913849453624349314783252813675103372641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6652502500659759995773000881314748091041556819827769617089748621558176114815587791683155913849453624349314783252813675103372641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P02AtanP5 * (q11EdgeS003G028082P02AtanDown ^ 2)) = q11EdgeS003G028082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P02AtanDown ^ 2) 5 q11EdgeS003G028082P02AtanP5 q11EdgeS003G028082P02AtanP6 q11EdgeS003G028082P02AtanP5_exact hBridge19
def q11EdgeS003G028082P02AtanSeries : QI := ⟨((-473227279755457009355163535617973871067509675398837768940347249001777232439301077802140986858025573869921945519708139917430590094563796681614749136741872748461 : Rat) / (4095 * 2 ^ 520)), ((-473227279742673448886413841621063145367581367012122059614034981209971615624020750300825274337447052665252950623862140703216180481637416343430963581039247833171 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS003G028082P02AtanShifted : QI := ⟨((283252024875851619346035926724328113258842793576138874371263986272283354593099415975871439186803845363171202644447753887588561134705389099488423543334764890034491293682969059 : Rat) / (390529632568359375 * 2 ^ 520)), ((283252024877070754677844116156009324013502369244374082362962309078249965736855391257270261194611760358184523245372689764134127503578460240907433714897099386694961364126324253 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS003G028082P02AtanPositive : QI := ⟨((1822327336801156238956062122740845081161900613840346513808654266073806139189026577161693915869014362504240642754432137000432164810942639341556545555886077353621849520614222307 : Rat) / (390529632568359375 * 2 ^ 520)), ((1822327336802375374294572579442193642395412195412836231064516163469045925489249591519269571824960848650377458869394361638744171665566889728366928060226112192559009751296824861 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS003G028082P02AtanValue : QI := ⟨((1494770363377 : Rat) / 1099511627776), ((1494770363379 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_efdcfd98f706be54 : q11EdgeS003G028082P02AtanSeries.lo = N3.frac (-473227279755457009355163535617973871067509675398837768940347249001777232439301077802140986858025573869921945519708139917430590094563796681614749136741872748461) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e61b58b9f88abb3 : q11EdgeS003G028082P02AtanSeries.hi = N3.frac (-473227279742673448886413841621063145367581367012122059614034981209971615624020750300825274337447052665252950623862140703216180481637416343430963581039247833171) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P02AtanSeries_exact : atser q11EdgeS003G028082P02AtanRatio = q11EdgeS003G028082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G028082P02AtanRatio q11EdgeS003G028082P02AtanDown q11EdgeS003G028082P02AtanUp q11EdgeS003G028082P02AtanH0 q11EdgeS003G028082P02AtanP6 q11EdgeS003G028082P02AtanSeries
    q11EdgeS003G028082P02AtanDown_exact q11EdgeS003G028082P02AtanUp_exact q11EdgeS003G028082P02AtanH0_exact q11EdgeS003G028082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P02AtanDown = N3.frac (-37032419479) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G028082P02AtanUp = N3.frac (-18516209739) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G028082P02AtanH0 = N3.frac (813101345029482755852784527586508168000722586008337467254256819759945312129964853097058369949305026355278265930368549509663) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_49b047e00cde6100
  have hBridge7 : q11EdgeS003G028082P02AtanP6 = N3.frac (6652502500659759995773000881314748091041556819827769617089748621558176114815587791683155913849453624349314783252813675103372641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_519914e92a099e7f
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-37032419479 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37032419478 rfl
  have hBridge11 : q11EdgeS003G028082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-37032419479 : Int) * (813101345029482755852784527586508168000722586008337467254256819759945312129964853097058369949305026355278265930368549509663 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (-30111110088070917037137258995784417938262563580170409278752064897746790880896445405416877856910631700511815229705122330510619979925577 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanH0) = N3.frac (-30111110088070917037137258995784417938262563580170409278752064897746790880896445405416877856910631700511815229705122330510619979925577) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G028082P02AtanDown) = N3.frac (37032419479) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-37032419479) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (37032419479 : Int) * (6652502500659759995773000881314748091041556819827769617089748621558176114815587791683155913849453624349314783252813675103372641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (246358263189528706418929035499484444336665414173075188993038778144204400486009313829561897260232552271860713479634160123455714329164074039 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G028082P02AtanDown) * q11EdgeS003G028082P02AtanP6) = N3.frac (246358263189528706418929035499484444336665414173075188993038778144204400486009313829561897260232552271860713479634160123455714329164074039) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (246358263189528706418929035499484444336665414173075188993038778144204400486009313829561897260232552271860713479634160123455714329164074039 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (246358263189528706418929035499484444336665414173075188993038778144204400486009313829561897260232552271860713479634160123455714329164074039 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G028082P02AtanDown) * q11EdgeS003G028082P02AtanP6) / (13 : Rat)) = N3.frac (246358263189528706418929035499484444336665414173075188993038778144204400486009313829561897260232552271860713479634160123455714329164074039) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-30111110088070917037137258995784417938262563580170409278752064897746790880896445405416877856910631700511815229705122330510619979925577 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (246358263189528706418929035499484444336665414173075188993038778144204400486009313829561897260232552271860713479634160123455714329164074039 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-473227279755457009355163535617973871067509675398837768940347249001777232439301077802140986858025573869921945519708139917430590094563796681614749136741872748461 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanH0) - (((-q11EdgeS003G028082P02AtanDown) * q11EdgeS003G028082P02AtanP6) / (13 : Rat))) = N3.frac (-473227279755457009355163535617973871067509675398837768940347249001777232439301077802140986858025573869921945519708139917430590094563796681614749136741872748461) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-30111110088070917037137258995784417938262563580170409278752064897746790880896445405416877856910631700511815229705122330510619979925577 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (246358263189528706418929035499484444336665414173075188993038778144204400486009313829561897260232552271860713479634160123455714329164074039 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-473227279755457009199957829808570786023584383034162569008248038072739863373686647571292214551839706157297950245761631986158340602394275803837649109368506103891 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanH0) + (((-q11EdgeS003G028082P02AtanDown) * q11EdgeS003G028082P02AtanP6) / (13 : Rat))) = N3.frac (-473227279755457009199957829808570786023584383034162569008248038072739863373686647571292214551839706157297950245761631986158340602394275803837649109368506103891) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-18516209739 : Int) * 1099511627776 - (-37032419479 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G028082P02AtanUp - q11EdgeS003G028082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-473227279755457009199957829808570786023584383034162569008248038072739863373686647571292214551839706157297950245761631986158340602394275803837649109368506103891 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-473227279742673448886413841621063145367581367012122059614034981209971615624020750300825274337447052665252950623862140703216180481637416343430963581039247833171 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanH0) + (((-q11EdgeS003G028082P02AtanDown) * q11EdgeS003G028082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G028082P02AtanUp - q11EdgeS003G028082P02AtanDown)) = N3.frac (-473227279742673448886413841621063145367581367012122059614034981209971615624020750300825274337447052665252950623862140703216180481637416343430963581039247833171) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G028082P02AtanSeries.lo = N3.frac (-473227279755457009355163535617973871067509675398837768940347249001777232439301077802140986858025573869921945519708139917430590094563796681614749136741872748461) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efdcfd98f706be54
  have hBridge53 : q11EdgeS003G028082P02AtanSeries.hi = N3.frac (-473227279742673448886413841621063145367581367012122059614034981209971615624020750300825274337447052665252950623862140703216180481637416343430963581039247833171) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e61b58b9f88abb3
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-473227279755457009355163535617973871067509675398837768940347249001777232439301077802140986858025573869921945519708139917430590094563796681614749136741872748461 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-473227279755457009355163535617973871067509675398837768940347249001777232439301077802140986858025573869921945519708139917430590094563796681614749136741872748461 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanH0) - (((-q11EdgeS003G028082P02AtanDown) * q11EdgeS003G028082P02AtanP6) / (13 : Rat))) = q11EdgeS003G028082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-473227279742673448886413841621063145367581367012122059614034981209971615624020750300825274337447052665252950623862140703216180481637416343430963581039247833171 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-473227279742673448886413841621063145367581367012122059614034981209971615624020750300825274337447052665252950623862140703216180481637416343430963581039247833171 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G028082P02AtanDown * q11EdgeS003G028082P02AtanH0) + (((-q11EdgeS003G028082P02AtanDown) * q11EdgeS003G028082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G028082P02AtanUp - q11EdgeS003G028082P02AtanDown)) = q11EdgeS003G028082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_1a44e0041608ede4 : q11EdgeS003G028082P02AtanShifted.lo = N3.frac (283252024875851619346035926724328113258842793576138874371263986272283354593099415975871439186803845363171202644447753887588561134705389099488423543334764890034491293682969059) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f89ba75e5bb18d4a : q11EdgeS003G028082P02AtanShifted.hi = N3.frac (283252024877070754677844116156009324013502369244374082362962309078249965736855391257270261194611760358184523245372689764134127503578460240907433714897099386694961364126324253) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P02AtanShifted_exact : atanS q11EdgeS003G028082P02AtanReduced = q11EdgeS003G028082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G028082P02AtanReduced q11EdgeS003G028082P02AtanRatio q11EdgeS003G028082P02AtanIndex q11EdgeS003G028082P02AtanSeries q11EdgeS003G028082P02AtanShifted
    q11EdgeS003G028082P02AtanIndex_exact q11EdgeS003G028082P02AtanRatio_exact q11EdgeS003G028082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G028082P02AtanSeries.lo = N3.frac (-473227279755457009355163535617973871067509675398837768940347249001777232439301077802140986858025573869921945519708139917430590094563796681614749136741872748461) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efdcfd98f706be54
  have hBridge9 : q11EdgeS003G028082P02AtanSeries.hi = N3.frac (-473227279742673448886413841621063145367581367012122059614034981209971615624020750300825274337447052665252950623862140703216180481637416343430963581039247833171) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e61b58b9f88abb3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-473227279755457009355163535617973871067509675398837768940347249001777232439301077802140986858025573869921945519708139917430590094563796681614749136741872748461 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (283252024875851619346035926724328113258842793576138874371263986272283354593099415975871439186803845363171202644447753887588561134705389099488423543334764890034491293682969059 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G028082P02AtanSeries.lo) = N3.frac (283252024875851619346035926724328113258842793576138874371263986272283354593099415975871439186803845363171202644447753887588561134705389099488423543334764890034491293682969059) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-473227279742673448886413841621063145367581367012122059614034981209971615624020750300825274337447052665252950623862140703216180481637416343430963581039247833171 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (283252024877070754677844116156009324013502369244374082362962309078249965736855391257270261194611760358184523245372689764134127503578460240907433714897099386694961364126324253 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G028082P02AtanSeries.hi) = N3.frac (283252024877070754677844116156009324013502369244374082362962309078249965736855391257270261194611760358184523245372689764134127503578460240907433714897099386694961364126324253) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G028082P02AtanShifted.lo = N3.frac (283252024875851619346035926724328113258842793576138874371263986272283354593099415975871439186803845363171202644447753887588561134705389099488423543334764890034491293682969059) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a44e0041608ede4
  have hBridge21 : q11EdgeS003G028082P02AtanShifted.hi = N3.frac (283252024877070754677844116156009324013502369244374082362962309078249965736855391257270261194611760358184523245372689764134127503578460240907433714897099386694961364126324253) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f89ba75e5bb18d4a
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (283252024875851619346035926724328113258842793576138874371263986272283354593099415975871439186803845363171202644447753887588561134705389099488423543334764890034491293682969059 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (283252024875851619346035926724328113258842793576138874371263986272283354593099415975871439186803845363171202644447753887588561134705389099488423543334764890034491293682969059 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G028082P02AtanSeries.lo) = q11EdgeS003G028082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (283252024877070754677844116156009324013502369244374082362962309078249965736855391257270261194611760358184523245372689764134127503578460240907433714897099386694961364126324253 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (283252024877070754677844116156009324013502369244374082362962309078249965736855391257270261194611760358184523245372689764134127503578460240907433714897099386694961364126324253 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G028082P02AtanSeries.hi) = q11EdgeS003G028082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G028082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_93c92e569e449d7c : q11EdgeS003G028082P02AtanPositive.lo = N3.frac (1822327336801156238956062122740845081161900613840346513808654266073806139189026577161693915869014362504240642754432137000432164810942639341556545555886077353621849520614222307) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c84476161bde0920 : q11EdgeS003G028082P02AtanPositive.hi = N3.frac (1822327336802375374294572579442193642395412195412836231064516163469045925489249591519269571824960848650377458869394361638744171665566889728366928060226112192559009751296824861) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P02AtanPositive_exact : atanP q11EdgeS003G028082P02AtanMagnitude = q11EdgeS003G028082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G028082P02AtanMagnitude q11EdgeS003G028082P02AtanReduced q11EdgeS003G028082P02AtanShifted q11EdgeS003G028082P02AtanPositive
    q11EdgeS003G028082P02AtanReduced_exact q11EdgeS003G028082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P02AtanMagnitude = N3.frac (377220764070471144941) (80918746130000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt7 : (1 : Int) * 80918746130000000000 < (377220764070471144941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296302017940471144940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G028082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G028082P02AtanShifted.lo = N3.frac (283252024875851619346035926724328113258842793576138874371263986272283354593099415975871439186803845363171202644447753887588561134705389099488423543334764890034491293682969059) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a44e0041608ede4
  have hBridge24 : q11EdgeS003G028082P02AtanShifted.hi = N3.frac (283252024877070754677844116156009324013502369244374082362962309078249965736855391257270261194611760358184523245372689764134127503578460240907433714897099386694961364126324253) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f89ba75e5bb18d4a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (283252024877070754677844116156009324013502369244374082362962309078249965736855391257270261194611760358184523245372689764134127503578460240907433714897099386694961364126324253 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1822327336801156238956062122740845081161900613840346513808654266073806139189026577161693915869014362504240642754432137000432164810942639341556545555886077353621849520614222307 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G028082P02AtanShifted.hi) = N3.frac (1822327336801156238956062122740845081161900613840346513808654266073806139189026577161693915869014362504240642754432137000432164810942639341556545555886077353621849520614222307) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (283252024875851619346035926724328113258842793576138874371263986272283354593099415975871439186803845363171202644447753887588561134705389099488423543334764890034491293682969059 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1822327336802375374294572579442193642395412195412836231064516163469045925489249591519269571824960848650377458869394361638744171665566889728366928060226112192559009751296824861 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G028082P02AtanShifted.lo) = N3.frac (1822327336802375374294572579442193642395412195412836231064516163469045925489249591519269571824960848650377458869394361638744171665566889728366928060226112192559009751296824861) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G028082P02AtanPositive.lo = N3.frac (1822327336801156238956062122740845081161900613840346513808654266073806139189026577161693915869014362504240642754432137000432164810942639341556545555886077353621849520614222307) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93c92e569e449d7c
  have hBridge46 : q11EdgeS003G028082P02AtanPositive.hi = N3.frac (1822327336802375374294572579442193642395412195412836231064516163469045925489249591519269571824960848650377458869394361638744171665566889728366928060226112192559009751296824861) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c84476161bde0920
  have hInt47 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (1822327336801156238956062122740845081161900613840346513808654266073806139189026577161693915869014362504240642754432137000432164810942639341556545555886077353621849520614222307 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1822327336801156238956062122740845081161900613840346513808654266073806139189026577161693915869014362504240642754432137000432164810942639341556545555886077353621849520614222307 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G028082P02AtanShifted.hi) = q11EdgeS003G028082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1822327336802375374294572579442193642395412195412836231064516163469045925489249591519269571824960848650377458869394361638744171665566889728366928060226112192559009751296824861 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1822327336802375374294572579442193642395412195412836231064516163469045925489249591519269571824960848650377458869394361638744171665566889728366928060226112192559009751296824861 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G028082P02AtanShifted.lo) = q11EdgeS003G028082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G028082P02AtanValue_exact : atanI q11EdgeS003G028082P02AtanArgument = q11EdgeS003G028082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G028082P02AtanArgument q11EdgeS003G028082P02AtanMagnitude q11EdgeS003G028082P02AtanPositive q11EdgeS003G028082P02AtanValue
    q11EdgeS003G028082P02AtanMagnitude_exact q11EdgeS003G028082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P02AtanArgument = N3.frac (377220764070471144941) (80918746130000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt7 : (0 : Int) * 80918746130000000000 ≤ (377220764070471144941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 377220764070471144941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G028082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082P02AtanPositive.lo = N3.frac (1822327336801156238956062122740845081161900613840346513808654266073806139189026577161693915869014362504240642754432137000432164810942639341556545555886077353621849520614222307) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93c92e569e449d7c
  have hBridge10 : q11EdgeS003G028082P02AtanPositive.hi = N3.frac (1822327336802375374294572579442193642395412195412836231064516163469045925489249591519269571824960848650377458869394361638744171665566889728366928060226112192559009751296824861) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c84476161bde0920
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1494770363377 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) ≤ (1822327336801156238956062122740845081161900613840346513808654266073806139189026577161693915869014362504240642754432137000432164810942639341556545555886077353621849520614222307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 854460096192323656192025173244322762511478991479347202796307741892321949092429126626073967060442959715260903886952657381587001931448986167772976258623191570268836105899999232 rfl
  have hInt13 : (1822327336801156238956062122740845081161900613840346513808654266073806139189026577161693915869014362504240642754432137000432164810942639341556545555886077353621849520614222307 : Int) * 1099511627776 < ((1494770363377 : Int)+1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 485993357741146439578376007606579090321235926375287828497100073343044840535285103598625135747014792638027193263283191696687464624091082287565055789226280429731163894100000767 rfl
  have hBridge14 : (rdn q11EdgeS003G028082P02AtanPositive.lo) = N3.frac (1494770363377) 1099511627776 := root129_rdn_cert (1494770363377 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1494770363379 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (1822327336802375374294572579442193642395412195412836231064516163469045925489249591519269571824960848650377458869394361638744171665566889728366928060226112192559009751296824861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 854460122783730587318548048607350404995138834639422854398891795453546307580143293595045193539308907926076767557324317996491871021590225716538034575120750583028829858494939135 rfl
  have hInt17 : (1822327336802375374294572579442193642395412195412836231064516163469045925489249591519269571824960848650377458869394361638744171665566889728366928060226112192559009751296824861 : Int) * 1099511627776 ≤ (1494770363379 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 485993331149739508451853132243551447837576083215212176894516019781820482047570936629653909268148844427211329592911531081782595533949842738799997472728721416971170141505060864 rfl
  have hBridge18 : (rup q11EdgeS003G028082P02AtanPositive.hi) = N3.frac (1494770363379) 1099511627776 := root129_rup_cert (1494770363379 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G028082P02AtanValue.lo = N3.frac (1494770363377) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G028082P02AtanValue.hi = N3.frac (1494770363379) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1494770363377 : Int) * 1099511627776 = (1494770363377 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G028082P02AtanPositive.lo) = q11EdgeS003G028082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1494770363379 : Int) * 1099511627776 = (1494770363379 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G028082P02AtanPositive.hi) = q11EdgeS003G028082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G028082P02 : EV := ⟨⟨((-165111068837 : Rat) / 1099511627776), ((-165111068833 : Rat) / 1099511627776)⟩, ⟨((688590570479 : Rat) / 1099511627776), ((43036910655 : Rat) / 68719476736)⟩, ⟨((1494770363377 : Rat) / 1099511627776), ((1494770363379 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G028082P02AtU_exact : edge q11EdgeS003G028082P02U q11EdgeS003G028082Y = q11EdgeS003G028082P02 := by
  refine q11Edge082_exact q11EdgeS003G028082P02U q11EdgeS003G028082Y q11EdgeS003G028082P02LogArgument q11EdgeS003G028082P02AtanArgument q11EdgeS003G028082P02LogValue q11EdgeS003G028082P02AtanValue q11EdgeS003G028082P02
    q11EdgeS003G028082P02LogArgument_exact q11EdgeS003G028082P02AtanArgument_exact q11EdgeS003G028082P02LogValue_exact q11EdgeS003G028082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P02U = N3.frac (377220764070471144941) (206243057412379045000) := rfl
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
  have hInt18 : (0 : Int) * 206243057412379045000 ≤ (377220764070471144941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 377220764070471144941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G028082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (41248611482475809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41248611482475808 rfl
  have hInt22 : (0 : Int) * 41248611482475809 ≤ (16183749226000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16183749226000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G028082P02LogValue.lo = N3.frac (688590570479) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G028082P02LogValue.hi = N3.frac (43036910655) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (688590570479 : Int) * (1099511627776 : Int) = (688590570479 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P02LogValue.lo) = N3.frac (688590570479) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (43036910655 : Int) * (68719476736 : Int) = (43036910655 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P02LogValue.hi) = N3.frac (43036910655) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G028082P02AtanValue.lo = N3.frac (1494770363377) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G028082P02AtanValue.hi = N3.frac (1494770363379) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((688590570479 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-410921057297 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P02LogValue.lo) - (1 : Rat)) = N3.frac (-410921057297) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (226766639772983906260662353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (377220764070471144941 : Int) * (-410921057297 : Int) * (226766639772983906260662353920000 : Int) = (-155007955206220192296085852684477 : Int) * 206243057412379045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P02LogValue.lo) - (1 : Rat))) = N3.frac (-155007955206220192296085852684477) (226766639772983906260662353920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16183749226000000 : Int) * (1494770363377 : Int) * (354322874645287353532284928 : Int) = (188992099307423925751578125 : Int) * 41248611482475809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G028082Y * q11EdgeS003G028082P02AtanValue.lo) = N3.frac (188992099307423925751578125) (354322874645287353532284928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (226766639772983906260662353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (226766639772983906260662353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-155007955206220192296085852684477 : Int) * 354322874645287353532284928 + (188992099307423925751578125 : Int) * 226766639772983906260662353920000) * (226766639772983906260662353920000 : Int) = (-34053011649468879815075852684477 : Int) * 226766639772983906260662353920000 * 354322874645287353532284928 := rfl
  have hBridge57 : ((q11EdgeS003G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P02AtanValue.lo)) = N3.frac (-34053011649468879815075852684477) (226766639772983906260662353920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((43036910655 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-25682566081 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P02LogValue.hi) - (1 : Rat)) = N3.frac (-25682566081) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (14172914985811494141291397120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (377220764070471144941 : Int) * (-25682566081 : Int) * (14172914985811494141291397120000 : Int) = (-9687997200365185720750961346221 : Int) * 206243057412379045000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS003G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P02LogValue.hi) - (1 : Rat))) = N3.frac (-9687997200365185720750961346221) (14172914985811494141291397120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16183749226000000 : Int) * (1494770363379 : Int) * (354322874645287353532284928 : Int) = (188992099307676796833234375 : Int) * 41248611482475809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G028082Y * q11EdgeS003G028082P02AtanValue.hi) = N3.frac (188992099307676796833234375) (354322874645287353532284928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (14172914985811494141291397120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (14172914985811494141291397120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9687997200365185720750961346221 : Int) * 354322874645287353532284928 + (188992099307676796833234375 : Int) * 14172914985811494141291397120000) * (14172914985811494141291397120000 : Int) = (-2128313228058113847421586346221 : Int) * 14172914985811494141291397120000 * 354322874645287353532284928 := rfl
  have hBridge77 : ((q11EdgeS003G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P02AtanValue.hi)) = N3.frac (-2128313228058113847421586346221) (14172914985811494141291397120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (226766639772983906260662353920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-165111068837 : Int) * 226766639772983906260662353920000 ≤ (-34053011649468879815075852684477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109709028168016533279091193806848 rfl
  have hInt80 : (-34053011649468879815075852684477 : Int) * 1099511627776 < ((-165111068837 : Int)+1) * 226766639772983906260662353920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117057611604967372981571160113151 rfl
  have hBridge81 : (rdn ((q11EdgeS003G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P02AtanValue.lo))) = N3.frac (-165111068837) 1099511627776 := root129_rdn_cert (-165111068837 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (14172914985811494141291397120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-165111068833 : Int)-1) * 14172914985811494141291397120000 < (-2128313228058113847421586346221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1381870608317087478761341845503 rfl
  have hInt84 : (-2128313228058113847421586346221 : Int) * 1099511627776 ≤ (-165111068833 : Int) * 14172914985811494141291397120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12791044377494406662530055274496 rfl
  have hBridge85 : (rup ((q11EdgeS003G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P02AtanValue.hi))) = N3.frac (-165111068833) 1099511627776 := root129_rup_cert (-165111068833 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G028082P02.g.lo = N3.frac (-165111068837) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-165111068837 : Int) * 1099511627776 = (-165111068837 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P02AtanValue.lo))) = q11EdgeS003G028082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G028082P02.g.hi = N3.frac (-165111068833) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-165111068833 : Int) * 1099511627776 = (-165111068833 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P02AtanValue.hi))) = q11EdgeS003G028082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G028082P02.l.lo = N3.frac (688590570479) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (688590570479 : Int) * 1099511627776 = (688590570479 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P02LogValue.lo) = q11EdgeS003G028082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G028082P02.l.hi = N3.frac (43036910655) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (43036910655 : Int) * 68719476736 = (43036910655 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P02LogValue.hi) = q11EdgeS003G028082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G028082P02.a.lo = N3.frac (1494770363377) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1494770363377 : Int) * 1099511627776 = (1494770363377 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G028082P02AtanValue.lo = q11EdgeS003G028082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G028082P02.a.hi = N3.frac (1494770363379) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1494770363379 : Int) * 1099511627776 = (1494770363379 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G028082P02AtanValue.hi = q11EdgeS003G028082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G028082P02_exact : edge (q11EdgeS003G028082X - pinnedEdge 2) q11EdgeS003G028082Y = q11EdgeS003G028082P02 := by
  rw [q11EdgeS003G028082P02U_exact]
  exact q11EdgeS003G028082P02AtU_exact

end Li2Lean.P0.Q11Data
end
