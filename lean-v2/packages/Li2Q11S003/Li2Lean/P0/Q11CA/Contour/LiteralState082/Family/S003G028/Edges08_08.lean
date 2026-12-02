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
def q11EdgeS003G028082P08U : Rat := ((222538471011186861191 : Rat) / 206243057412379045000)
def q11EdgeS003G028082P08LogArgument : Rat := ((56071214555248244946493903785306701938481 : Rat) / 42536198730805878937137606755112025000000)
def q11EdgeS003G028082P08AtanArgument : Rat := ((222538471011186861191 : Rat) / 80918746130000000000)
theorem q11EdgeS003G028082P08U_exact : q11EdgeS003G028082X - pinnedEdge 8 = q11EdgeS003G028082P08U := by
  have hBridge1 : q11EdgeS003G028082X = N3.frac (480342292776660667441) (206243057412379045000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((480342292776660667441 : Int) * 32 - (40 : Int) * 206243057412379045000) * (206243057412379045000 : Int) = (222538471011186861191 : Int) * 206243057412379045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G028082X - pinnedEdge 8) = N3.frac (222538471011186861191) (206243057412379045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G028082P08U = N3.frac (222538471011186861191) (206243057412379045000) := rfl
  have hInt9 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (222538471011186861191 : Int) * 206243057412379045000 = (222538471011186861191 : Int) * 206243057412379045000 := rfl
  have hBridge12 : (q11EdgeS003G028082X - pinnedEdge 8) = q11EdgeS003G028082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G028082P08LogArgument_exact : q11EdgeS003G028082P08U ^ 2 + q11EdgeS003G028082Y ^ 2 = q11EdgeS003G028082P08LogArgument := by
  have hBridge1 : q11EdgeS003G028082P08U = N3.frac (222538471011186861191) (206243057412379045000) := rfl
  have hInt2 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (222538471011186861191 : Int) * (222538471011186861191 : Int) * (42536198730805878937137606755112025000000 : Int) = (49523371079996854969593903785306701938481 : Int) * 206243057412379045000 * 206243057412379045000 := rfl
  have hBridge6 : (q11EdgeS003G028082P08U * q11EdgeS003G028082P08U) = N3.frac (49523371079996854969593903785306701938481) (42536198730805878937137606755112025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P08U ^ 2) = (q11EdgeS003G028082P08U * q11EdgeS003G028082P08U) := pow_two q11EdgeS003G028082P08U
  have hBridge8 : (q11EdgeS003G028082P08U ^ 2) = N3.frac (49523371079996854969593903785306701938481) (42536198730805878937137606755112025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((49523371079996854969593903785306701938481 : Int) * 1701447949232235157485504270204481 + (261913739010055599076000000000000 : Int) * 42536198730805878937137606755112025000000) * (42536198730805878937137606755112025000000 : Int) = (56071214555248244946493903785306701938481 : Int) * 42536198730805878937137606755112025000000 * 1701447949232235157485504270204481 := rfl
  have hBridge21 : ((q11EdgeS003G028082P08U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = N3.frac (56071214555248244946493903785306701938481) (42536198730805878937137606755112025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G028082P08LogArgument = N3.frac (56071214555248244946493903785306701938481) (42536198730805878937137606755112025000000) := rfl
  have hInt23 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56071214555248244946493903785306701938481 : Int) * 42536198730805878937137606755112025000000 = (56071214555248244946493903785306701938481 : Int) * 42536198730805878937137606755112025000000 := rfl
  have hBridge26 : ((q11EdgeS003G028082P08U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = q11EdgeS003G028082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G028082P08AtanArgument_exact : q11EdgeS003G028082P08U / q11EdgeS003G028082Y = q11EdgeS003G028082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G028082P08U = N3.frac (222538471011186861191) (206243057412379045000) := rfl
  have hBridge2 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16183749226000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (222538471011186861191 : Int) * 41248611482475809 * (80918746130000000000 : Int) = (222538471011186861191 : Int) * 206243057412379045000 * (16183749226000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G028082P08U / q11EdgeS003G028082Y) = N3.frac (222538471011186861191) (80918746130000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G028082P08AtanArgument = N3.frac (222538471011186861191) (80918746130000000000) := rfl
  have hInt10 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (222538471011186861191 : Int) * 80918746130000000000 = (222538471011186861191 : Int) * 80918746130000000000 := rfl
  have hBridge13 : (q11EdgeS003G028082P08U / q11EdgeS003G028082Y) = q11EdgeS003G028082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G028082P08LogK : Int := 0
def q11EdgeS003G028082P08LogDown : Rat := ((45293005007 : Rat) / 34359738368)
def q11EdgeS003G028082P08LogUp : Rat := ((1449376160225 : Rat) / 1099511627776)
def q11EdgeS003G028082P08LogY : Rat := ((10933266639 : Rat) / 79652743375)
theorem q11EdgeS003G028082P08LogK_exact : logRed q11EdgeS003G028082P08LogArgument = q11EdgeS003G028082P08LogK := by
  have hBridge1 : q11EdgeS003G028082P08LogArgument = N3.frac (56071214555248244946493903785306701938481) (42536198730805878937137606755112025000000) := rfl
  have hInt2 : (42536198730805878937137606755112025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5298509620259664269398705983734201939921 : Int) * 56071214555248244946493903785306701938481 + (-6984495056100606121243023761540033734776 : Int) * 42536198730805878937137606755112025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G028082P08LogArgument.num = (56071214555248244946493903785306701938481 : Int) ∧ q11EdgeS003G028082P08LogArgument.den = (42536198730805878937137606755112025000000 : Nat) := N3.canonical hInt2 (5298509620259664269398705983734201939921) (-6984495056100606121243023761540033734776) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 56071214555248244946493903785306701938481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (56071214555248244946493903785306701938481 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 56071214555248244946493903785306701938481 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 42536198730805878937137606755112025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (42536198730805878937137606755112025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 42536198730805878937137606755112025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (85072397461611757874275213510224050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56071214555248244946493903785306701938481 : Int) * 1 * (85072397461611757874275213510224050000000 : Int) = (56071214555248244946493903785306701938481 : Int) * 42536198730805878937137606755112025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G028082P08LogArgument / pow2z (1 : Int)) = N3.frac (56071214555248244946493903785306701938481) (85072397461611757874275213510224050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (85072397461611757874275213510224050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85072397461611757874275213510224049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (56071214555248244946493903785306701938481 : Int) * 3 ≤ (4 : Int) * 85072397461611757874275213510224050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172075946180702296657619142684976094184557 rfl
  have hBridge42 : (q11EdgeS003G028082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (85072397461611757874275213510224050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85072397461611757874275213510224049999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (56071214555248244946493903785306701938481 : Int) * 3 < (2 : Int) * 85072397461611757874275213510224050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1931151257478780909068715664527994184556 rfl
  have hBridge46 : (q11EdgeS003G028082P08LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G028082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G028082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 56071214555248244946493903785306701938481 : Int) - (Nat.log2 42536198730805878937137606755112025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS003G028082P08LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS003G028082P08LogDown_exact : rdn (q11EdgeS003G028082P08LogArgument / pow2z q11EdgeS003G028082P08LogK) = q11EdgeS003G028082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G028082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G028082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G028082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P08LogArgument = N3.frac (56071214555248244946493903785306701938481) (42536198730805878937137606755112025000000) := rfl
  have hInt10 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56071214555248244946493903785306701938481 : Int) * 1 * (42536198730805878937137606755112025000000 : Int) = (56071214555248244946493903785306701938481 : Int) * 42536198730805878937137606755112025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P08LogArgument / pow2z q11EdgeS003G028082P08LogK) = N3.frac (56071214555248244946493903785306701938481) (42536198730805878937137606755112025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (42536198730805878937137606755112025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1449376160224 : Int) * 42536198730805878937137606755112025000000 ≤ (56071214555248244946493903785306701938481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37934649852775422810148802312205322848256 rfl
  have hInt18 : (56071214555248244946493903785306701938481 : Int) * 1099511627776 < ((1449376160224 : Int)+1) * 42536198730805878937137606755112025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4601548878030456126988804442906702151743 rfl
  have hBridge19 : (rdn (q11EdgeS003G028082P08LogArgument / pow2z q11EdgeS003G028082P08LogK)) = N3.frac (1449376160224) 1099511627776 := root129_rdn_cert (1449376160224 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G028082P08LogDown = N3.frac (45293005007) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1449376160224 : Int) * 34359738368 = (45293005007 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G028082P08LogArgument / pow2z q11EdgeS003G028082P08LogK)) = q11EdgeS003G028082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G028082P08LogUp_exact : rup (q11EdgeS003G028082P08LogArgument / pow2z q11EdgeS003G028082P08LogK) = q11EdgeS003G028082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G028082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G028082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G028082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P08LogArgument = N3.frac (56071214555248244946493903785306701938481) (42536198730805878937137606755112025000000) := rfl
  have hInt10 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56071214555248244946493903785306701938481 : Int) * 1 * (42536198730805878937137606755112025000000 : Int) = (56071214555248244946493903785306701938481 : Int) * 42536198730805878937137606755112025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P08LogArgument / pow2z q11EdgeS003G028082P08LogK) = N3.frac (56071214555248244946493903785306701938481) (42536198730805878937137606755112025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (42536198730805878937137606755112025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1449376160225 : Int)-1) * 42536198730805878937137606755112025000000 < (56071214555248244946493903785306701938481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37934649852775422810148802312205322848255 rfl
  have hInt18 : (56071214555248244946493903785306701938481 : Int) * 1099511627776 ≤ (1449376160225 : Int) * 42536198730805878937137606755112025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4601548878030456126988804442906702151744 rfl
  have hBridge19 : (rup (q11EdgeS003G028082P08LogArgument / pow2z q11EdgeS003G028082P08LogK)) = N3.frac (1449376160225) 1099511627776 := root129_rup_cert (1449376160225 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G028082P08LogUp = N3.frac (1449376160225) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1449376160225 : Int) * 1099511627776 = (1449376160225 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G028082P08LogArgument / pow2z q11EdgeS003G028082P08LogK)) = q11EdgeS003G028082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G028082P08LogY_exact : logCoordinate q11EdgeS003G028082P08LogDown = q11EdgeS003G028082P08LogY := by
  have hBridge1 : q11EdgeS003G028082P08LogDown = N3.frac (45293005007) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((45293005007 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (10933266639 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS003G028082P08LogDown - (1 : Rat)) = N3.frac (10933266639) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((45293005007 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (79652743375 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS003G028082P08LogDown + (1 : Rat)) = N3.frac (79652743375) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10933266639 : Int) * 34359738368 * (79652743375 : Int) = (10933266639 : Int) * 34359738368 * (79652743375 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G028082P08LogDown - (1 : Rat)) / (q11EdgeS003G028082P08LogDown + (1 : Rat))) = N3.frac (10933266639) (79652743375) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G028082P08LogDown = ((q11EdgeS003G028082P08LogDown - (1 : Rat)) / (q11EdgeS003G028082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G028082P08LogDown = N3.frac (10933266639) (79652743375) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G028082P08LogY = N3.frac (10933266639) (79652743375) := rfl
  have hInt23 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10933266639 : Int) * 79652743375 = (10933266639 : Int) * 79652743375 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G028082P08LogDown = q11EdgeS003G028082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G028082P08LogH0 : Rat := ((796614331682827231747814614409402031880714958222868287268648767212010667988147258438635536146616698931646402332 : Rat) / 791586005120477827679218462522286714123662823049243438468266869859982449227460303361979101784527301788330078125)
def q11EdgeS003G028082P08LogH1 : Rat := ((126195785204300434615342147720142385746893451668927395565340047201217166383211825269320301 : Rat) / 374298326809629740395901749137774446268889579629334494075268791726395630300045013427734375)
def q11EdgeS003G028082P08LogH2 : Rat := ((3986727701783113046866608390952579890872994678022317498591409814752 : Rat) / 19665054508885833046261719351090725482944602812918681842803955078125)
def q11EdgeS003G028082P08LogH3 : Rat := ((449376392679733511856306690503588975979335287 : Rat) / 3099514540716631321720021857024857186767578125)
def q11EdgeS003G028082P08LogH4 : Rat := ((70865981673394903503764 : Rat) / 628111393189197032671875)
def q11EdgeS003G028082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082P08LogP1 : Rat := ((119536319399470356321 : Rat) / 6344559527163606390625)
def q11EdgeS003G028082P08LogP2 : Rat := ((14288931655572193048038010377226704655041 : Rat) / 40253435593722484697662621519803340087890625)
def q11EdgeS003G028082P08LogP3 : Rat := ((1708046298257680415617694334616624778306413266424857658864161 : Rat) / 255390318297218610990411939624554876401877958609333530426025390625)
def q11EdgeS003G028082P08LogP4 : Rat := ((204173567857613093739089929128969331364705801081614313097798921721531258806711681 : Rat) / 1620339077097964244138102810120235698133721123936512961364799964183530867099761962890625)
def q11EdgeS003G028082P08LogP5 : Rat := ((24406156820357073255183331686557298330640193942982541126832586959832382302100325534299023475382885601 : Rat) / 10280337728837374385444395617172554728878737961678486213873595712467304535421562381324403919279575347900390625)
def q11EdgeS003G028082P08LogP6 : Rat := ((2917422156991764963992207579667906094038547547314165594015461235843614204352278755726124819418382875015187801936650233921 : Rat) / 65224214679954635241058103142493562011596669909505926390385267947446470460726433576019568047668134382498697959817945957183837890625)
theorem q11EdgeS003G028082P08LogH6_exact : hsum (q11EdgeS003G028082P08LogY ^ 2) 6 0 = q11EdgeS003G028082P08LogH6 := by
  have hBridge1 : q11EdgeS003G028082P08LogY = N3.frac (10933266639) (79652743375) := rfl
  have hInt2 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10933266639 : Int) * (10933266639 : Int) * (6344559527163606390625 : Int) = (119536319399470356321 : Int) * 79652743375 * 79652743375 := rfl
  have hBridge6 : (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogY) = N3.frac (119536319399470356321) (6344559527163606390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P08LogY ^ 2) = (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogY) := pow_two q11EdgeS003G028082P08LogY
  have hBridge8 : (q11EdgeS003G028082P08LogY ^ 2) = N3.frac (119536319399470356321) (6344559527163606390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G028082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G028082P08LogH5_exact : hsum (q11EdgeS003G028082P08LogY ^ 2) 5 1 = q11EdgeS003G028082P08LogH5 := by
  have hBridge1 : q11EdgeS003G028082P08LogY = N3.frac (10933266639) (79652743375) := rfl
  have hInt2 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10933266639 : Int) * (10933266639 : Int) * (6344559527163606390625 : Int) = (119536319399470356321 : Int) * 79652743375 * 79652743375 := rfl
  have hBridge6 : (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogY) = N3.frac (119536319399470356321) (6344559527163606390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P08LogY ^ 2) = (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogY) := pow_two q11EdgeS003G028082P08LogY
  have hBridge8 : (q11EdgeS003G028082P08LogY ^ 2) = N3.frac (119536319399470356321) (6344559527163606390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119536319399470356321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6344559527163606390625 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G028082P08LogY ^ 2) * q11EdgeS003G028082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082P08LogY ^ 2) * q11EdgeS003G028082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082P08LogY ^ 2) * q11EdgeS003G028082P08LogH6)) = q11EdgeS003G028082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P08LogY ^ 2) 5 0 q11EdgeS003G028082P08LogH6 q11EdgeS003G028082P08LogH5 q11EdgeS003G028082P08LogH6_exact hBridge32
theorem q11EdgeS003G028082P08LogH4_exact : hsum (q11EdgeS003G028082P08LogY ^ 2) 4 2 = q11EdgeS003G028082P08LogH4 := by
  have hBridge1 : q11EdgeS003G028082P08LogY = N3.frac (10933266639) (79652743375) := rfl
  have hInt2 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10933266639 : Int) * (10933266639 : Int) * (6344559527163606390625 : Int) = (119536319399470356321 : Int) * 79652743375 * 79652743375 := rfl
  have hBridge6 : (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogY) = N3.frac (119536319399470356321) (6344559527163606390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P08LogY ^ 2) = (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogY) := pow_two q11EdgeS003G028082P08LogY
  have hBridge8 : (q11EdgeS003G028082P08LogY ^ 2) = N3.frac (119536319399470356321) (6344559527163606390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P08LogH4 = N3.frac (70865981673394903503764) (628111393189197032671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69790154798799670296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119536319399470356321 : Int) * (1 : Int) * (69790154798799670296875 : Int) = (119536319399470356321 : Int) * 6344559527163606390625 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G028082P08LogY ^ 2) * q11EdgeS003G028082P08LogH5) = N3.frac (119536319399470356321) (69790154798799670296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69790154798799670296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (628111393189197032671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69790154798799670296875 + (119536319399470356321 : Int) * 9) * (628111393189197032671875 : Int) = (70865981673394903503764 : Int) * 9 * 69790154798799670296875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082P08LogY ^ 2) * q11EdgeS003G028082P08LogH5)) = N3.frac (70865981673394903503764) (628111393189197032671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (628111393189197032671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (628111393189197032671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70865981673394903503764 : Int) * 628111393189197032671875 = (70865981673394903503764 : Int) * 628111393189197032671875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082P08LogY ^ 2) * q11EdgeS003G028082P08LogH5)) = q11EdgeS003G028082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P08LogY ^ 2) 4 1 q11EdgeS003G028082P08LogH5 q11EdgeS003G028082P08LogH4 q11EdgeS003G028082P08LogH5_exact hBridge32
theorem q11EdgeS003G028082P08LogH3_exact : hsum (q11EdgeS003G028082P08LogY ^ 2) 3 3 = q11EdgeS003G028082P08LogH3 := by
  have hBridge1 : q11EdgeS003G028082P08LogY = N3.frac (10933266639) (79652743375) := rfl
  have hInt2 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10933266639 : Int) * (10933266639 : Int) * (6344559527163606390625 : Int) = (119536319399470356321 : Int) * 79652743375 * 79652743375 := rfl
  have hBridge6 : (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogY) = N3.frac (119536319399470356321) (6344559527163606390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P08LogY ^ 2) = (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogY) := pow_two q11EdgeS003G028082P08LogY
  have hBridge8 : (q11EdgeS003G028082P08LogY ^ 2) = N3.frac (119536319399470356321) (6344559527163606390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P08LogH3 = N3.frac (449376392679733511856306690503588975979335287) (3099514540716631321720021857024857186767578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P08LogH4 = N3.frac (70865981673394903503764) (628111393189197032671875) := rfl
  have hInt19 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (628111393189197032671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (442787791530947331674288836717836740966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119536319399470356321 : Int) * (70865981673394903503764 : Int) * (442787791530947331674288836717836740966796875 : Int) = (941228735540882883145407683678890716076916 : Int) * 6344559527163606390625 * 628111393189197032671875 := rfl
  have hBridge23 : ((q11EdgeS003G028082P08LogY ^ 2) * q11EdgeS003G028082P08LogH4) = N3.frac (941228735540882883145407683678890716076916) (442787791530947331674288836717836740966796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (442787791530947331674288836717836740966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3099514540716631321720021857024857186767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 442787791530947331674288836717836740966796875 + (941228735540882883145407683678890716076916 : Int) * 7) * (3099514540716631321720021857024857186767578125 : Int) = (449376392679733511856306690503588975979335287 : Int) * 7 * 442787791530947331674288836717836740966796875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082P08LogY ^ 2) * q11EdgeS003G028082P08LogH4)) = N3.frac (449376392679733511856306690503588975979335287) (3099514540716631321720021857024857186767578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3099514540716631321720021857024857186767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3099514540716631321720021857024857186767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (449376392679733511856306690503588975979335287 : Int) * 3099514540716631321720021857024857186767578125 = (449376392679733511856306690503588975979335287 : Int) * 3099514540716631321720021857024857186767578125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082P08LogY ^ 2) * q11EdgeS003G028082P08LogH4)) = q11EdgeS003G028082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P08LogY ^ 2) 3 2 q11EdgeS003G028082P08LogH4 q11EdgeS003G028082P08LogH3 q11EdgeS003G028082P08LogH4_exact hBridge32
theorem q11EdgeS003G028082P08LogH2_exact : hsum (q11EdgeS003G028082P08LogY ^ 2) 2 4 = q11EdgeS003G028082P08LogH2 := by
  have hBridge1 : q11EdgeS003G028082P08LogY = N3.frac (10933266639) (79652743375) := rfl
  have hInt2 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10933266639 : Int) * (10933266639 : Int) * (6344559527163606390625 : Int) = (119536319399470356321 : Int) * 79652743375 * 79652743375 := rfl
  have hBridge6 : (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogY) = N3.frac (119536319399470356321) (6344559527163606390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P08LogY ^ 2) = (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogY) := pow_two q11EdgeS003G028082P08LogY
  have hBridge8 : (q11EdgeS003G028082P08LogY ^ 2) = N3.frac (119536319399470356321) (6344559527163606390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P08LogH2 = N3.frac (3986727701783113046866608390952579890872994678022317498591409814752) (19665054508885833046261719351090725482944602812918681842803955078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P08LogH3 = N3.frac (449376392679733511856306690503588975979335287) (3099514540716631321720021857024857186767578125) := rfl
  have hInt19 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3099514540716631321720021857024857186767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19665054508885833046261719351090725482944602812918681842803955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119536319399470356321 : Int) * (449376392679733511856306690503588975979335287 : Int) * (19665054508885833046261719351090725482944602812918681842803955078125 : Int) = (53716800005946437614264520734434794284074115438581130030618799127 : Int) * 6344559527163606390625 * 3099514540716631321720021857024857186767578125 := rfl
  have hBridge23 : ((q11EdgeS003G028082P08LogY ^ 2) * q11EdgeS003G028082P08LogH3) = N3.frac (53716800005946437614264520734434794284074115438581130030618799127) (19665054508885833046261719351090725482944602812918681842803955078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19665054508885833046261719351090725482944602812918681842803955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19665054508885833046261719351090725482944602812918681842803955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19665054508885833046261719351090725482944602812918681842803955078125 + (53716800005946437614264520734434794284074115438581130030618799127 : Int) * 5) * (19665054508885833046261719351090725482944602812918681842803955078125 : Int) = (3986727701783113046866608390952579890872994678022317498591409814752 : Int) * 5 * 19665054508885833046261719351090725482944602812918681842803955078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082P08LogY ^ 2) * q11EdgeS003G028082P08LogH3)) = N3.frac (3986727701783113046866608390952579890872994678022317498591409814752) (19665054508885833046261719351090725482944602812918681842803955078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19665054508885833046261719351090725482944602812918681842803955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19665054508885833046261719351090725482944602812918681842803955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3986727701783113046866608390952579890872994678022317498591409814752 : Int) * 19665054508885833046261719351090725482944602812918681842803955078125 = (3986727701783113046866608390952579890872994678022317498591409814752 : Int) * 19665054508885833046261719351090725482944602812918681842803955078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082P08LogY ^ 2) * q11EdgeS003G028082P08LogH3)) = q11EdgeS003G028082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P08LogY ^ 2) 2 3 q11EdgeS003G028082P08LogH3 q11EdgeS003G028082P08LogH2 q11EdgeS003G028082P08LogH3_exact hBridge32
theorem q11EdgeS003G028082P08LogH1_exact : hsum (q11EdgeS003G028082P08LogY ^ 2) 1 5 = q11EdgeS003G028082P08LogH1 := by
  have hBridge1 : q11EdgeS003G028082P08LogY = N3.frac (10933266639) (79652743375) := rfl
  have hInt2 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10933266639 : Int) * (10933266639 : Int) * (6344559527163606390625 : Int) = (119536319399470356321 : Int) * 79652743375 * 79652743375 := rfl
  have hBridge6 : (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogY) = N3.frac (119536319399470356321) (6344559527163606390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P08LogY ^ 2) = (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogY) := pow_two q11EdgeS003G028082P08LogY
  have hBridge8 : (q11EdgeS003G028082P08LogY ^ 2) = N3.frac (119536319399470356321) (6344559527163606390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P08LogH1 = N3.frac (126195785204300434615342147720142385746893451668927395565340047201217166383211825269320301) (374298326809629740395901749137774446268889579629334494075268791726395630300045013427734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P08LogH2 = N3.frac (3986727701783113046866608390952579890872994678022317498591409814752) (19665054508885833046261719351090725482944602812918681842803955078125) := rfl
  have hInt19 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19665054508885833046261719351090725482944602812918681842803955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124766108936543246798633916379258148756296526543111498025089597242131876766681671142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119536319399470356321 : Int) * (3986727701783113046866608390952579890872994678022317498591409814752 : Int) * (124766108936543246798633916379258148756296526543111498025089597242131876766681671142578125 : Int) = (476558755919062605569410446961412330198975041938632513416816653028429872176718042247392 : Int) * 6344559527163606390625 * 19665054508885833046261719351090725482944602812918681842803955078125 := rfl
  have hBridge23 : ((q11EdgeS003G028082P08LogY ^ 2) * q11EdgeS003G028082P08LogH2) = N3.frac (476558755919062605569410446961412330198975041938632513416816653028429872176718042247392) (124766108936543246798633916379258148756296526543111498025089597242131876766681671142578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124766108936543246798633916379258148756296526543111498025089597242131876766681671142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (374298326809629740395901749137774446268889579629334494075268791726395630300045013427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124766108936543246798633916379258148756296526543111498025089597242131876766681671142578125 + (476558755919062605569410446961412330198975041938632513416816653028429872176718042247392 : Int) * 3) * (374298326809629740395901749137774446268889579629334494075268791726395630300045013427734375 : Int) = (126195785204300434615342147720142385746893451668927395565340047201217166383211825269320301 : Int) * 3 * 124766108936543246798633916379258148756296526543111498025089597242131876766681671142578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082P08LogY ^ 2) * q11EdgeS003G028082P08LogH2)) = N3.frac (126195785204300434615342147720142385746893451668927395565340047201217166383211825269320301) (374298326809629740395901749137774446268889579629334494075268791726395630300045013427734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (374298326809629740395901749137774446268889579629334494075268791726395630300045013427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (374298326809629740395901749137774446268889579629334494075268791726395630300045013427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (126195785204300434615342147720142385746893451668927395565340047201217166383211825269320301 : Int) * 374298326809629740395901749137774446268889579629334494075268791726395630300045013427734375 = (126195785204300434615342147720142385746893451668927395565340047201217166383211825269320301 : Int) * 374298326809629740395901749137774446268889579629334494075268791726395630300045013427734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082P08LogY ^ 2) * q11EdgeS003G028082P08LogH2)) = q11EdgeS003G028082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P08LogY ^ 2) 1 4 q11EdgeS003G028082P08LogH2 q11EdgeS003G028082P08LogH1 q11EdgeS003G028082P08LogH2_exact hBridge32
theorem q11EdgeS003G028082P08LogH0_exact : hsum (q11EdgeS003G028082P08LogY ^ 2) 0 6 = q11EdgeS003G028082P08LogH0 := by
  have hBridge1 : q11EdgeS003G028082P08LogY = N3.frac (10933266639) (79652743375) := rfl
  have hInt2 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10933266639 : Int) * (10933266639 : Int) * (6344559527163606390625 : Int) = (119536319399470356321 : Int) * 79652743375 * 79652743375 := rfl
  have hBridge6 : (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogY) = N3.frac (119536319399470356321) (6344559527163606390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P08LogY ^ 2) = (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogY) := pow_two q11EdgeS003G028082P08LogY
  have hBridge8 : (q11EdgeS003G028082P08LogY ^ 2) = N3.frac (119536319399470356321) (6344559527163606390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P08LogH0 = N3.frac (796614331682827231747814614409402031880714958222868287268648767212010667988147258438635536146616698931646402332) (791586005120477827679218462522286714123662823049243438468266869859982449227460303361979101784527301788330078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P08LogH1 = N3.frac (126195785204300434615342147720142385746893451668927395565340047201217166383211825269320301) (374298326809629740395901749137774446268889579629334494075268791726395630300045013427734375) := rfl
  have hInt19 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (374298326809629740395901749137774446268889579629334494075268791726395630300045013427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (791586005120477827679218462522286714123662823049243438468266869859982449227460303361979101784527301788330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119536319399470356321 : Int) * (126195785204300434615342147720142385746893451668927395565340047201217166383211825269320301 : Int) * (791586005120477827679218462522286714123662823049243438468266869859982449227460303361979101784527301788330078125 : Int) = (5028326562349404068596151887115317757052135173624848800381897352028218760686955076656434362089397143316324207 : Int) * 6344559527163606390625 * 374298326809629740395901749137774446268889579629334494075268791726395630300045013427734375 := rfl
  have hBridge23 : ((q11EdgeS003G028082P08LogY ^ 2) * q11EdgeS003G028082P08LogH1) = N3.frac (5028326562349404068596151887115317757052135173624848800381897352028218760686955076656434362089397143316324207) (791586005120477827679218462522286714123662823049243438468266869859982449227460303361979101784527301788330078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (791586005120477827679218462522286714123662823049243438468266869859982449227460303361979101784527301788330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (791586005120477827679218462522286714123662823049243438468266869859982449227460303361979101784527301788330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 791586005120477827679218462522286714123662823049243438468266869859982449227460303361979101784527301788330078125 + (5028326562349404068596151887115317757052135173624848800381897352028218760686955076656434362089397143316324207 : Int) * 1) * (791586005120477827679218462522286714123662823049243438468266869859982449227460303361979101784527301788330078125 : Int) = (796614331682827231747814614409402031880714958222868287268648767212010667988147258438635536146616698931646402332 : Int) * 1 * 791586005120477827679218462522286714123662823049243438468266869859982449227460303361979101784527301788330078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082P08LogY ^ 2) * q11EdgeS003G028082P08LogH1)) = N3.frac (796614331682827231747814614409402031880714958222868287268648767212010667988147258438635536146616698931646402332) (791586005120477827679218462522286714123662823049243438468266869859982449227460303361979101784527301788330078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (791586005120477827679218462522286714123662823049243438468266869859982449227460303361979101784527301788330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (791586005120477827679218462522286714123662823049243438468266869859982449227460303361979101784527301788330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (796614331682827231747814614409402031880714958222868287268648767212010667988147258438635536146616698931646402332 : Int) * 791586005120477827679218462522286714123662823049243438468266869859982449227460303361979101784527301788330078125 = (796614331682827231747814614409402031880714958222868287268648767212010667988147258438635536146616698931646402332 : Int) * 791586005120477827679218462522286714123662823049243438468266869859982449227460303361979101784527301788330078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082P08LogY ^ 2) * q11EdgeS003G028082P08LogH1)) = q11EdgeS003G028082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P08LogY ^ 2) 0 5 q11EdgeS003G028082P08LogH1 q11EdgeS003G028082P08LogH0 q11EdgeS003G028082P08LogH1_exact hBridge32
theorem q11EdgeS003G028082P08LogP0_exact : (q11EdgeS003G028082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G028082P08LogP0 := by
  have hBridge1 : q11EdgeS003G028082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G028082P08LogP1_exact : (q11EdgeS003G028082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G028082P08LogP1 := by
  have hBridge1 : q11EdgeS003G028082P08LogP1 = N3.frac (119536319399470356321) (6344559527163606390625) := rfl
  have hBridge2 : q11EdgeS003G028082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082P08LogY = N3.frac (10933266639) (79652743375) := rfl
  have hInt4 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10933266639 : Int) * (10933266639 : Int) * (6344559527163606390625 : Int) = (119536319399470356321 : Int) * 79652743375 * 79652743375 := rfl
  have hBridge8 : (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogY) = N3.frac (119536319399470356321) (6344559527163606390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P08LogY ^ 2) = (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogY) := pow_two q11EdgeS003G028082P08LogY
  have hBridge10 : (q11EdgeS003G028082P08LogY ^ 2) = N3.frac (119536319399470356321) (6344559527163606390625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (119536319399470356321 : Int) * (6344559527163606390625 : Int) = (119536319399470356321 : Int) * 1 * 6344559527163606390625 := rfl
  have hBridge15 : (q11EdgeS003G028082P08LogP0 * (q11EdgeS003G028082P08LogY ^ 2)) = N3.frac (119536319399470356321) (6344559527163606390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119536319399470356321 : Int) * 6344559527163606390625 = (119536319399470356321 : Int) * 6344559527163606390625 := rfl
  have hBridge19 : (q11EdgeS003G028082P08LogP0 * (q11EdgeS003G028082P08LogY ^ 2)) = q11EdgeS003G028082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P08LogY ^ 2) 0 q11EdgeS003G028082P08LogP0 q11EdgeS003G028082P08LogP1 q11EdgeS003G028082P08LogP0_exact hBridge19
theorem q11EdgeS003G028082P08LogP2_exact : (q11EdgeS003G028082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G028082P08LogP2 := by
  have hBridge1 : q11EdgeS003G028082P08LogP2 = N3.frac (14288931655572193048038010377226704655041) (40253435593722484697662621519803340087890625) := rfl
  have hBridge2 : q11EdgeS003G028082P08LogP1 = N3.frac (119536319399470356321) (6344559527163606390625) := rfl
  have hBridge3 : q11EdgeS003G028082P08LogY = N3.frac (10933266639) (79652743375) := rfl
  have hInt4 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10933266639 : Int) * (10933266639 : Int) * (6344559527163606390625 : Int) = (119536319399470356321 : Int) * 79652743375 * 79652743375 := rfl
  have hBridge8 : (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogY) = N3.frac (119536319399470356321) (6344559527163606390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P08LogY ^ 2) = (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogY) := pow_two q11EdgeS003G028082P08LogY
  have hBridge10 : (q11EdgeS003G028082P08LogY ^ 2) = N3.frac (119536319399470356321) (6344559527163606390625) := hBridge9.trans hBridge8
  have hInt11 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40253435593722484697662621519803340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119536319399470356321 : Int) * (119536319399470356321 : Int) * (40253435593722484697662621519803340087890625 : Int) = (14288931655572193048038010377226704655041 : Int) * 6344559527163606390625 * 6344559527163606390625 := rfl
  have hBridge15 : (q11EdgeS003G028082P08LogP1 * (q11EdgeS003G028082P08LogY ^ 2)) = N3.frac (14288931655572193048038010377226704655041) (40253435593722484697662621519803340087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40253435593722484697662621519803340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40253435593722484697662621519803340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14288931655572193048038010377226704655041 : Int) * 40253435593722484697662621519803340087890625 = (14288931655572193048038010377226704655041 : Int) * 40253435593722484697662621519803340087890625 := rfl
  have hBridge19 : (q11EdgeS003G028082P08LogP1 * (q11EdgeS003G028082P08LogY ^ 2)) = q11EdgeS003G028082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P08LogY ^ 2) 1 q11EdgeS003G028082P08LogP1 q11EdgeS003G028082P08LogP2 q11EdgeS003G028082P08LogP1_exact hBridge19
theorem q11EdgeS003G028082P08LogP3_exact : (q11EdgeS003G028082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G028082P08LogP3 := by
  have hBridge1 : q11EdgeS003G028082P08LogP3 = N3.frac (1708046298257680415617694334616624778306413266424857658864161) (255390318297218610990411939624554876401877958609333530426025390625) := rfl
  have hBridge2 : q11EdgeS003G028082P08LogP2 = N3.frac (14288931655572193048038010377226704655041) (40253435593722484697662621519803340087890625) := rfl
  have hBridge3 : q11EdgeS003G028082P08LogY = N3.frac (10933266639) (79652743375) := rfl
  have hInt4 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10933266639 : Int) * (10933266639 : Int) * (6344559527163606390625 : Int) = (119536319399470356321 : Int) * 79652743375 * 79652743375 := rfl
  have hBridge8 : (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogY) = N3.frac (119536319399470356321) (6344559527163606390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P08LogY ^ 2) = (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogY) := pow_two q11EdgeS003G028082P08LogY
  have hBridge10 : (q11EdgeS003G028082P08LogY ^ 2) = N3.frac (119536319399470356321) (6344559527163606390625) := hBridge9.trans hBridge8
  have hInt11 : (40253435593722484697662621519803340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (255390318297218610990411939624554876401877958609333530426025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14288931655572193048038010377226704655041 : Int) * (119536319399470356321 : Int) * (255390318297218610990411939624554876401877958609333530426025390625 : Int) = (1708046298257680415617694334616624778306413266424857658864161 : Int) * 40253435593722484697662621519803340087890625 * 6344559527163606390625 := rfl
  have hBridge15 : (q11EdgeS003G028082P08LogP2 * (q11EdgeS003G028082P08LogY ^ 2)) = N3.frac (1708046298257680415617694334616624778306413266424857658864161) (255390318297218610990411939624554876401877958609333530426025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (255390318297218610990411939624554876401877958609333530426025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (255390318297218610990411939624554876401877958609333530426025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1708046298257680415617694334616624778306413266424857658864161 : Int) * 255390318297218610990411939624554876401877958609333530426025390625 = (1708046298257680415617694334616624778306413266424857658864161 : Int) * 255390318297218610990411939624554876401877958609333530426025390625 := rfl
  have hBridge19 : (q11EdgeS003G028082P08LogP2 * (q11EdgeS003G028082P08LogY ^ 2)) = q11EdgeS003G028082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P08LogY ^ 2) 2 q11EdgeS003G028082P08LogP2 q11EdgeS003G028082P08LogP3 q11EdgeS003G028082P08LogP2_exact hBridge19
theorem q11EdgeS003G028082P08LogP4_exact : (q11EdgeS003G028082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G028082P08LogP4 := by
  have hBridge1 : q11EdgeS003G028082P08LogP4 = N3.frac (204173567857613093739089929128969331364705801081614313097798921721531258806711681) (1620339077097964244138102810120235698133721123936512961364799964183530867099761962890625) := rfl
  have hBridge2 : q11EdgeS003G028082P08LogP3 = N3.frac (1708046298257680415617694334616624778306413266424857658864161) (255390318297218610990411939624554876401877958609333530426025390625) := rfl
  have hBridge3 : q11EdgeS003G028082P08LogY = N3.frac (10933266639) (79652743375) := rfl
  have hInt4 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10933266639 : Int) * (10933266639 : Int) * (6344559527163606390625 : Int) = (119536319399470356321 : Int) * 79652743375 * 79652743375 := rfl
  have hBridge8 : (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogY) = N3.frac (119536319399470356321) (6344559527163606390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P08LogY ^ 2) = (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogY) := pow_two q11EdgeS003G028082P08LogY
  have hBridge10 : (q11EdgeS003G028082P08LogY ^ 2) = N3.frac (119536319399470356321) (6344559527163606390625) := hBridge9.trans hBridge8
  have hInt11 : (255390318297218610990411939624554876401877958609333530426025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1620339077097964244138102810120235698133721123936512961364799964183530867099761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1708046298257680415617694334616624778306413266424857658864161 : Int) * (119536319399470356321 : Int) * (1620339077097964244138102810120235698133721123936512961364799964183530867099761962890625 : Int) = (204173567857613093739089929128969331364705801081614313097798921721531258806711681 : Int) * 255390318297218610990411939624554876401877958609333530426025390625 * 6344559527163606390625 := rfl
  have hBridge15 : (q11EdgeS003G028082P08LogP3 * (q11EdgeS003G028082P08LogY ^ 2)) = N3.frac (204173567857613093739089929128969331364705801081614313097798921721531258806711681) (1620339077097964244138102810120235698133721123936512961364799964183530867099761962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1620339077097964244138102810120235698133721123936512961364799964183530867099761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1620339077097964244138102810120235698133721123936512961364799964183530867099761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (204173567857613093739089929128969331364705801081614313097798921721531258806711681 : Int) * 1620339077097964244138102810120235698133721123936512961364799964183530867099761962890625 = (204173567857613093739089929128969331364705801081614313097798921721531258806711681 : Int) * 1620339077097964244138102810120235698133721123936512961364799964183530867099761962890625 := rfl
  have hBridge19 : (q11EdgeS003G028082P08LogP3 * (q11EdgeS003G028082P08LogY ^ 2)) = q11EdgeS003G028082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P08LogY ^ 2) 3 q11EdgeS003G028082P08LogP3 q11EdgeS003G028082P08LogP4 q11EdgeS003G028082P08LogP3_exact hBridge19
theorem q11EdgeS003G028082P08LogP5_exact : (q11EdgeS003G028082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G028082P08LogP5 := by
  have hBridge1 : q11EdgeS003G028082P08LogP5 = N3.frac (24406156820357073255183331686557298330640193942982541126832586959832382302100325534299023475382885601) (10280337728837374385444395617172554728878737961678486213873595712467304535421562381324403919279575347900390625) := rfl
  have hBridge2 : q11EdgeS003G028082P08LogP4 = N3.frac (204173567857613093739089929128969331364705801081614313097798921721531258806711681) (1620339077097964244138102810120235698133721123936512961364799964183530867099761962890625) := rfl
  have hBridge3 : q11EdgeS003G028082P08LogY = N3.frac (10933266639) (79652743375) := rfl
  have hInt4 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10933266639 : Int) * (10933266639 : Int) * (6344559527163606390625 : Int) = (119536319399470356321 : Int) * 79652743375 * 79652743375 := rfl
  have hBridge8 : (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogY) = N3.frac (119536319399470356321) (6344559527163606390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P08LogY ^ 2) = (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogY) := pow_two q11EdgeS003G028082P08LogY
  have hBridge10 : (q11EdgeS003G028082P08LogY ^ 2) = N3.frac (119536319399470356321) (6344559527163606390625) := hBridge9.trans hBridge8
  have hInt11 : (1620339077097964244138102810120235698133721123936512961364799964183530867099761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10280337728837374385444395617172554728878737961678486213873595712467304535421562381324403919279575347900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (204173567857613093739089929128969331364705801081614313097798921721531258806711681 : Int) * (119536319399470356321 : Int) * (10280337728837374385444395617172554728878737961678486213873595712467304535421562381324403919279575347900390625 : Int) = (24406156820357073255183331686557298330640193942982541126832586959832382302100325534299023475382885601 : Int) * 1620339077097964244138102810120235698133721123936512961364799964183530867099761962890625 * 6344559527163606390625 := rfl
  have hBridge15 : (q11EdgeS003G028082P08LogP4 * (q11EdgeS003G028082P08LogY ^ 2)) = N3.frac (24406156820357073255183331686557298330640193942982541126832586959832382302100325534299023475382885601) (10280337728837374385444395617172554728878737961678486213873595712467304535421562381324403919279575347900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10280337728837374385444395617172554728878737961678486213873595712467304535421562381324403919279575347900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10280337728837374385444395617172554728878737961678486213873595712467304535421562381324403919279575347900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24406156820357073255183331686557298330640193942982541126832586959832382302100325534299023475382885601 : Int) * 10280337728837374385444395617172554728878737961678486213873595712467304535421562381324403919279575347900390625 = (24406156820357073255183331686557298330640193942982541126832586959832382302100325534299023475382885601 : Int) * 10280337728837374385444395617172554728878737961678486213873595712467304535421562381324403919279575347900390625 := rfl
  have hBridge19 : (q11EdgeS003G028082P08LogP4 * (q11EdgeS003G028082P08LogY ^ 2)) = q11EdgeS003G028082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P08LogY ^ 2) 4 q11EdgeS003G028082P08LogP4 q11EdgeS003G028082P08LogP5 q11EdgeS003G028082P08LogP4_exact hBridge19
theorem q11EdgeS003G028082P08LogP6_exact : (q11EdgeS003G028082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G028082P08LogP6 := by
  have hBridge1 : q11EdgeS003G028082P08LogP6 = N3.frac (2917422156991764963992207579667906094038547547314165594015461235843614204352278755726124819418382875015187801936650233921) (65224214679954635241058103142493562011596669909505926390385267947446470460726433576019568047668134382498697959817945957183837890625) := rfl
  have hBridge2 : q11EdgeS003G028082P08LogP5 = N3.frac (24406156820357073255183331686557298330640193942982541126832586959832382302100325534299023475382885601) (10280337728837374385444395617172554728878737961678486213873595712467304535421562381324403919279575347900390625) := rfl
  have hBridge3 : q11EdgeS003G028082P08LogY = N3.frac (10933266639) (79652743375) := rfl
  have hInt4 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10933266639 : Int) * (10933266639 : Int) * (6344559527163606390625 : Int) = (119536319399470356321 : Int) * 79652743375 * 79652743375 := rfl
  have hBridge8 : (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogY) = N3.frac (119536319399470356321) (6344559527163606390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P08LogY ^ 2) = (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogY) := pow_two q11EdgeS003G028082P08LogY
  have hBridge10 : (q11EdgeS003G028082P08LogY ^ 2) = N3.frac (119536319399470356321) (6344559527163606390625) := hBridge9.trans hBridge8
  have hInt11 : (10280337728837374385444395617172554728878737961678486213873595712467304535421562381324403919279575347900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (65224214679954635241058103142493562011596669909505926390385267947446470460726433576019568047668134382498697959817945957183837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24406156820357073255183331686557298330640193942982541126832586959832382302100325534299023475382885601 : Int) * (119536319399470356321 : Int) * (65224214679954635241058103142493562011596669909505926390385267947446470460726433576019568047668134382498697959817945957183837890625 : Int) = (2917422156991764963992207579667906094038547547314165594015461235843614204352278755726124819418382875015187801936650233921 : Int) * 10280337728837374385444395617172554728878737961678486213873595712467304535421562381324403919279575347900390625 * 6344559527163606390625 := rfl
  have hBridge15 : (q11EdgeS003G028082P08LogP5 * (q11EdgeS003G028082P08LogY ^ 2)) = N3.frac (2917422156991764963992207579667906094038547547314165594015461235843614204352278755726124819418382875015187801936650233921) (65224214679954635241058103142493562011596669909505926390385267947446470460726433576019568047668134382498697959817945957183837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (65224214679954635241058103142493562011596669909505926390385267947446470460726433576019568047668134382498697959817945957183837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (65224214679954635241058103142493562011596669909505926390385267947446470460726433576019568047668134382498697959817945957183837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2917422156991764963992207579667906094038547547314165594015461235843614204352278755726124819418382875015187801936650233921 : Int) * 65224214679954635241058103142493562011596669909505926390385267947446470460726433576019568047668134382498697959817945957183837890625 = (2917422156991764963992207579667906094038547547314165594015461235843614204352278755726124819418382875015187801936650233921 : Int) * 65224214679954635241058103142493562011596669909505926390385267947446470460726433576019568047668134382498697959817945957183837890625 := rfl
  have hBridge19 : (q11EdgeS003G028082P08LogP5 * (q11EdgeS003G028082P08LogY ^ 2)) = q11EdgeS003G028082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P08LogY ^ 2) 5 q11EdgeS003G028082P08LogP5 q11EdgeS003G028082P08LogP6 q11EdgeS003G028082P08LogP5_exact hBridge19
def q11EdgeS003G028082P08LogPositive : QI := ⟨((303758914159 : Rat) / 1099511627776), ((75939728547 : Rat) / 274877906944)⟩
theorem q11EdgeS003G028082P08LogPositive_exact : logPos q11EdgeS003G028082P08LogArgument q11EdgeS003G028082P08LogK = q11EdgeS003G028082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G028082P08LogArgument q11EdgeS003G028082P08LogK q11EdgeS003G028082P08LogDown q11EdgeS003G028082P08LogUp q11EdgeS003G028082P08LogY q11EdgeS003G028082P08LogH0 q11EdgeS003G028082P08LogP6 q11EdgeS003G028082P08LogPositive
    q11EdgeS003G028082P08LogDown_exact q11EdgeS003G028082P08LogUp_exact q11EdgeS003G028082P08LogY_exact q11EdgeS003G028082P08LogH0_exact q11EdgeS003G028082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P08LogDown = N3.frac (45293005007) (34359738368) := rfl
  have hBridge5 : q11EdgeS003G028082P08LogUp = N3.frac (1449376160225) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G028082P08LogY = N3.frac (10933266639) (79652743375) := rfl
  have hBridge7 : q11EdgeS003G028082P08LogH0 = N3.frac (796614331682827231747814614409402031880714958222868287268648767212010667988147258438635536146616698931646402332) (791586005120477827679218462522286714123662823049243438468266869859982449227460303361979101784527301788330078125) := rfl
  have hBridge8 : q11EdgeS003G028082P08LogP6 = N3.frac (2917422156991764963992207579667906094038547547314165594015461235843614204352278755726124819418382875015187801936650233921) (65224214679954635241058103142493562011596669909505926390385267947446470460726433576019568047668134382498697959817945957183837890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (45293005007 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45293005006 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G028082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (79652743375 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79652743374 rfl
  have hInt15 : (0 : Int) * 79652743375 ≤ (10933266639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10933266639 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G028082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (791586005120477827679218462522286714123662823049243438468266869859982449227460303361979101784527301788330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (63051996925102856365510260015849758858264102859369422592215464065971704210318862546691371126555957715027034282684326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10933266639 : Int) * (796614331682827231747814614409402031880714958222868287268648767212010667988147258438635536146616698931646402332 : Int) * (63051996925102856365510260015849758858264102859369422592215464065971704210318862546691371126555957715027034282684326171875 : Int) = (8709596896737135702069103184878963923100235280206364572085385997167553276426915668106445136031682967149676551960827402148 : Int) * 79652743375 * 791586005120477827679218462522286714123662823049243438468266869859982449227460303361979101784527301788330078125 := rfl
  have hBridge21 : (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogH0) = N3.frac (8709596896737135702069103184878963923100235280206364572085385997167553276426915668106445136031682967149676551960827402148) (63051996925102856365510260015849758858264102859369422592215464065971704210318862546691371126555957715027034282684326171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (63051996925102856365510260015849758858264102859369422592215464065971704210318862546691371126555957715027034282684326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (63051996925102856365510260015849758858264102859369422592215464065971704210318862546691371126555957715027034282684326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (8709596896737135702069103184878963923100235280206364572085385997167553276426915668106445136031682967149676551960827402148 : Int) * (63051996925102856365510260015849758858264102859369422592215464065971704210318862546691371126555957715027034282684326171875 : Int) = (17419193793474271404138206369757927846200470560412729144170771994335106552853831336212890272063365934299353103921654804296 : Int) * 1 * 63051996925102856365510260015849758858264102859369422592215464065971704210318862546691371126555957715027034282684326171875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogH0)) = N3.frac (17419193793474271404138206369757927846200470560412729144170771994335106552853831336212890272063365934299353103921654804296) (63051996925102856365510260015849758858264102859369422592215464065971704210318862546691371126555957715027034282684326171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (65224214679954635241058103142493562011596669909505926390385267947446470460726433576019568047668134382498697959817945957183837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5195287633738334317497732353073320752499358322306460027814997815198566698157760629709670207679259675134182879865014911047182977199554443359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10933266639 : Int) * (2917422156991764963992207579667906094038547547314165594015461235843614204352278755726124819418382875015187801936650233921 : Int) * (5195287633738334317497732353073320752499358322306460027814997815198566698157760629709670207679259675134182879865014911047182977199554443359375 : Int) = (31896954340917484478545039386746052396936448679065240741170860380046698201631297923608870708896904870732459413233717593940015461519 : Int) * 79652743375 * 65224214679954635241058103142493562011596669909505926390385267947446470460726433576019568047668134382498697959817945957183837890625 := rfl
  have hBridge31 : (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogP6) = N3.frac (31896954340917484478545039386746052396936448679065240741170860380046698201631297923608870708896904870732459413233717593940015461519) (5195287633738334317497732353073320752499358322306460027814997815198566698157760629709670207679259675134182879865014911047182977199554443359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (79652743375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (10933266639 : Int) * (10933266639 : Int) * (6344559527163606390625 : Int) = (119536319399470356321 : Int) * 79652743375 * 79652743375 := rfl
  have hBridge36 : (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogY) = N3.frac (119536319399470356321) (6344559527163606390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G028082P08LogY ^ 2) = (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogY) := pow_two q11EdgeS003G028082P08LogY
  have hBridge38 : (q11EdgeS003G028082P08LogY ^ 2) = N3.frac (119536319399470356321) (6344559527163606390625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6344559527163606390625 - (119536319399470356321 : Int) * 1) * (6344559527163606390625 : Int) = (6225023207764136034304 : Int) * 1 * 6344559527163606390625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G028082P08LogY ^ 2)) = N3.frac (6225023207764136034304) (6344559527163606390625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5195287633738334317497732353073320752499358322306460027814997815198566698157760629709670207679259675134182879865014911047182977199554443359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6344559527163606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5097404469540756163929677165788478825038742791600497914274938427853016443733105996240863141704121936740477136000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6225023207764136034304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (31896954340917484478545039386746052396936448679065240741170860380046698201631297923608870708896904870732459413233717593940015461519 : Int) * 6344559527163606390625 * (5097404469540756163929677165788478825038742791600497914274938427853016443733105996240863141704121936740477136000000000000000000000000000000000 : Int) = (31896954340917484478545039386746052396936448679065240741170860380046698201631297923608870708896904870732459413233717593940015461519 : Int) * 5195287633738334317497732353073320752499358322306460027814997815198566698157760629709670207679259675134182879865014911047182977199554443359375 * (6225023207764136034304 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogP6) / ((1 : Rat) - (q11EdgeS003G028082P08LogY ^ 2))) = N3.frac (31896954340917484478545039386746052396936448679065240741170860380046698201631297923608870708896904870732459413233717593940015461519) (5097404469540756163929677165788478825038742791600497914274938427853016443733105996240863141704121936740477136000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5097404469540756163929677165788478825038742791600497914274938427853016443733105996240863141704121936740477136000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2548702234770378081964838582894239412519371395800248957137469213926508221866552998120431570852060968370238568000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (31896954340917484478545039386746052396936448679065240741170860380046698201631297923608870708896904870732459413233717593940015461519 : Int) * (2548702234770378081964838582894239412519371395800248957137469213926508221866552998120431570852060968370238568000000000000000000000000000000000 : Int) = (31896954340917484478545039386746052396936448679065240741170860380046698201631297923608870708896904870732459413233717593940015461519 : Int) * 1 * 5097404469540756163929677165788478825038742791600497914274938427853016443733105996240863141704121936740477136000000000000000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogP6) / ((1 : Rat) - (q11EdgeS003G028082P08LogY ^ 2)))) = N3.frac (31896954340917484478545039386746052396936448679065240741170860380046698201631297923608870708896904870732459413233717593940015461519) (2548702234770378081964838582894239412519371395800248957137469213926508221866552998120431570852060968370238568000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G028082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G028082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G028082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G028082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1449376160225 : Int) * 34359738368 - (45293005007 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge70 : (q11EdgeS003G028082P08LogUp - q11EdgeS003G028082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1449376160224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (45293005007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 34359738368 * (1449376160224 : Int) = (1 : Int) * 1099511627776 * (45293005007 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G028082P08LogUp - q11EdgeS003G028082P08LogDown) / q11EdgeS003G028082P08LogDown) = N3.frac (1) (1449376160224) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (63051996925102856365510260015849758858264102859369422592215464065971704210318862546691371126555957715027034282684326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2548702234770378081964838582894239412519371395800248957137469213926508221866552998120431570852060968370238568000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (196250072077319112311292570882856434763991597476619169699585129472341133083724580855273230955608694564508369736000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((17419193793474271404138206369757927846200470560412729144170771994335106552853831336212890272063365934299353103921654804296 : Int) * 2548702234770378081964838582894239412519371395800248957137469213926508221866552998120431570852060968370238568000000000000000000000000000000000 - (31896954340917484478545039386746052396936448679065240741170860380046698201631297923608870708896904870732459413233717593940015461519 : Int) * 63051996925102856365510260015849758858264102859369422592215464065971704210318862546691371126555957715027034282684326171875) * (196250072077319112311292570882856434763991597476619169699585129472341133083724580855273230955608694564508369736000000000000000000000000000000000 : Int) = (54217442810003103672896898811208173229694469602310760466152370331704867959051547049140426003464716952378493545670230305285468640134606140748029 : Int) * 63051996925102856365510260015849758858264102859369422592215464065971704210318862546691371126555957715027034282684326171875 * 2548702234770378081964838582894239412519371395800248957137469213926508221866552998120431570852060968370238568000000000000000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogP6) / ((1 : Rat) - (q11EdgeS003G028082P08LogY ^ 2))))) = N3.frac (54217442810003103672896898811208173229694469602310760466152370331704867959051547049140426003464716952378493545670230305285468640134606140748029) (196250072077319112311292570882856434763991597476619169699585129472341133083724580855273230955608694564508369736000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G028082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (196250072077319112311292570882856434763991597476619169699585129472341133083724580855273230955608694564508369736000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (196250072077319112311292570882856434763991597476619169699585129472341133083724580855273230955608694564508369736000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((54217442810003103672896898811208173229694469602310760466152370331704867959051547049140426003464716952378493545670230305285468640134606140748029 : Int) * 1 + (0 : Int) * 196250072077319112311292570882856434763991597476619169699585129472341133083724580855273230955608694564508369736000000000000000000000000000000000) * (196250072077319112311292570882856434763991597476619169699585129472341133083724580855273230955608694564508369736000000000000000000000000000000000 : Int) = (54217442810003103672896898811208173229694469602310760466152370331704867959051547049140426003464716952378493545670230305285468640134606140748029 : Int) * 196250072077319112311292570882856434763991597476619169699585129472341133083724580855273230955608694564508369736000000000000000000000000000000000 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogP6) / ((1 : Rat) - (q11EdgeS003G028082P08LogY ^ 2))))) + ((q11EdgeS003G028082P08LogK : Rat) * L2.lo)) = N3.frac (54217442810003103672896898811208173229694469602310760466152370331704867959051547049140426003464716952378493545670230305285468640134606140748029) (196250072077319112311292570882856434763991597476619169699585129472341133083724580855273230955608694564508369736000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (63051996925102856365510260015849758858264102859369422592215464065971704210318862546691371126555957715027034282684326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2548702234770378081964838582894239412519371395800248957137469213926508221866552998120431570852060968370238568000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (39250014415463822462258514176571286952798319495323833939917025894468226616744916171054646191121738912901673947200000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((17419193793474271404138206369757927846200470560412729144170771994335106552853831336212890272063365934299353103921654804296 : Int) * 2548702234770378081964838582894239412519371395800248957137469213926508221866552998120431570852060968370238568000000000000000000000000000000000 + (31896954340917484478545039386746052396936448679065240741170860380046698201631297923608870708896904870732459413233717593940015461519 : Int) * 63051996925102856365510260015849758858264102859369422592215464065971704210318862546691371126555957715027034282684326171875) * (39250014415463822462258514176571286952798319495323833939917025894468226616744916171054646191121738912901673947200000000000000000000000000000000 : Int) = (10843488562983046928279638284180821859050672334287794712545683481169036091515747714438329176740096608309723379152605810984692229920273704364391 : Int) * 63051996925102856365510260015849758858264102859369422592215464065971704210318862546691371126555957715027034282684326171875 * 2548702234770378081964838582894239412519371395800248957137469213926508221866552998120431570852060968370238568000000000000000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogP6) / ((1 : Rat) - (q11EdgeS003G028082P08LogY ^ 2))))) = N3.frac (10843488562983046928279638284180821859050672334287794712545683481169036091515747714438329176740096608309723379152605810984692229920273704364391) (39250014415463822462258514176571286952798319495323833939917025894468226616744916171054646191121738912901673947200000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (39250014415463822462258514176571286952798319495323833939917025894468226616744916171054646191121738912901673947200000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1449376160224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (39250014415463822462258514176571286952798319495323833939917025894468226616744916171054646191121738912901673947200000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((10843488562983046928279638284180821859050672334287794712545683481169036091515747714438329176740096608309723379152605810984692229920273704364391 : Int) * 1449376160224 + (1 : Int) * 39250014415463822462258514176571286952798319495323833939917025894468226616744916171054646191121738912901673947200000000000000000000000000000000) * (39250014415463822462258514176571286952798319495323833939917025894468226616744916171054646191121738912901673947200000000000000000000000000000000 : Int) = (10843488563010127554753719217133427057962725449882367774656860656890632987750628880042799678777092479509119030702605810984692229920273704364391 : Int) * 39250014415463822462258514176571286952798319495323833939917025894468226616744916171054646191121738912901673947200000000000000000000000000000000 * 1449376160224 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogP6) / ((1 : Rat) - (q11EdgeS003G028082P08LogY ^ 2))))) + ((q11EdgeS003G028082P08LogUp - q11EdgeS003G028082P08LogDown) / q11EdgeS003G028082P08LogDown)) = N3.frac (10843488563010127554753719217133427057962725449882367774656860656890632987750628880042799678777092479509119030702605810984692229920273704364391) (39250014415463822462258514176571286952798319495323833939917025894468226616744916171054646191121738912901673947200000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G028082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (39250014415463822462258514176571286952798319495323833939917025894468226616744916171054646191121738912901673947200000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (39250014415463822462258514176571286952798319495323833939917025894468226616744916171054646191121738912901673947200000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((10843488563010127554753719217133427057962725449882367774656860656890632987750628880042799678777092479509119030702605810984692229920273704364391 : Int) * 1 + (0 : Int) * 39250014415463822462258514176571286952798319495323833939917025894468226616744916171054646191121738912901673947200000000000000000000000000000000) * (39250014415463822462258514176571286952798319495323833939917025894468226616744916171054646191121738912901673947200000000000000000000000000000000 : Int) = (10843488563010127554753719217133427057962725449882367774656860656890632987750628880042799678777092479509119030702605810984692229920273704364391 : Int) * 39250014415463822462258514176571286952798319495323833939917025894468226616744916171054646191121738912901673947200000000000000000000000000000000 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogP6) / ((1 : Rat) - (q11EdgeS003G028082P08LogY ^ 2))))) + ((q11EdgeS003G028082P08LogUp - q11EdgeS003G028082P08LogDown) / q11EdgeS003G028082P08LogDown)) + ((q11EdgeS003G028082P08LogK : Rat) * L2.hi)) = N3.frac (10843488563010127554753719217133427057962725449882367774656860656890632987750628880042799678777092479509119030702605810984692229920273704364391) (39250014415463822462258514176571286952798319495323833939917025894468226616744916171054646191121738912901673947200000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (196250072077319112311292570882856434763991597476619169699585129472341133083724580855273230955608694564508369736000000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (303758914159 : Int) * 196250072077319112311292570882856434763991597476619169699585129472341133083724580855273230955608694564508369736000000000000000000000000000000000 ≤ (54217442810003103672896898811208173229694469602310760466152370331704867959051547049140426003464716952378493545670230305285468640134606140748029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46760967582953340193847248780646329484012232829488093751817221736023493076243092340246160278231542579927227845231040873401961562510728053653504 rfl
  have hInt114 : (54217442810003103672896898811208173229694469602310760466152370331704867959051547049140426003464716952378493545670230305285468640134606140748029 : Int) * 1099511627776 < ((303758914159 : Int)+1) * 196250072077319112311292570882856434763991597476619169699585129472341133083724580855273230955608694564508369736000000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149489104494365772117445322102210105279979364647131075947767907736317640007481488515027070677377151984581141890768959126598038437489271946346495 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogP6) / ((1 : Rat) - (q11EdgeS003G028082P08LogY ^ 2))))) + ((q11EdgeS003G028082P08LogK : Rat) * L2.lo))) = N3.frac (303758914159) 1099511627776 := root129_rdn_cert (303758914159 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (39250014415463822462258514176571286952798319495323833939917025894468226616744916171054646191121738912901673947200000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((303758914188 : Int)-1) * 39250014415463822462258514176571286952798319495323833939917025894468226616744916171054646191121738912901673947200000000000000000000000000000000 < (10843488563010127554753719217133427057962725449882367774656860656890632987750628880042799678777092479509119030702605810984692229920273704364391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20316276984465329249186253698741510635662478102957638125801540294807900191637629703896181491241147187383067274255535138019391389140943860924415 rfl
  have hInt118 : (10843488563010127554753719217133427057962725449882367774656860656890632987750628880042799678777092479509119030702605810984692229920273704364391 : Int) * 1099511627776 ≤ (303758914188 : Int) * 39250014415463822462258514176571286952798319495323833939917025894468226616744916171054646191121738912901673947200000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18933737430998493213072260477829776317135841392366195814115485599660326425107286467158464699880591725518606672944464861980608610859056139075584 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogP6) / ((1 : Rat) - (q11EdgeS003G028082P08LogY ^ 2))))) + ((q11EdgeS003G028082P08LogUp - q11EdgeS003G028082P08LogDown) / q11EdgeS003G028082P08LogDown)) + ((q11EdgeS003G028082P08LogK : Rat) * L2.hi))) = N3.frac (303758914188) 1099511627776 := root129_rup_cert (303758914188 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G028082P08LogPositive.lo = N3.frac (303758914159) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G028082P08LogPositive.hi = N3.frac (75939728547) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (303758914159 : Int) * 1099511627776 = (303758914159 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogP6) / ((1 : Rat) - (q11EdgeS003G028082P08LogY ^ 2))))) + ((q11EdgeS003G028082P08LogK : Rat) * L2.lo))) = q11EdgeS003G028082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (303758914188 : Int) * 274877906944 = (75939728547 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082P08LogY * q11EdgeS003G028082P08LogP6) / ((1 : Rat) - (q11EdgeS003G028082P08LogY ^ 2))))) + ((q11EdgeS003G028082P08LogUp - q11EdgeS003G028082P08LogDown) / q11EdgeS003G028082P08LogDown)) + ((q11EdgeS003G028082P08LogK : Rat) * L2.hi))) = q11EdgeS003G028082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G028082P08LogValue : QI := ⟨((303758914159 : Rat) / 1099511627776), ((75939728547 : Rat) / 274877906944)⟩
theorem q11EdgeS003G028082P08LogValue_exact : logI q11EdgeS003G028082P08LogArgument = q11EdgeS003G028082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G028082P08LogArgument q11EdgeS003G028082P08LogK q11EdgeS003G028082P08LogPositive q11EdgeS003G028082P08LogValue q11EdgeS003G028082P08LogK_exact q11EdgeS003G028082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P08LogArgument = N3.frac (56071214555248244946493903785306701938481) (42536198730805878937137606755112025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42536198730805878937137606755112025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42536198730805878937137606755112024999999 rfl
  have hInt7 : (0 : Int) * 42536198730805878937137606755112025000000 < (56071214555248244946493903785306701938481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56071214555248244946493903785306701938480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G028082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082P08LogPositive.lo = N3.frac (303758914159) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G028082P08LogPositive.hi = N3.frac (75939728547) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G028082P08LogValue.lo = N3.frac (303758914159) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G028082P08LogValue.hi = N3.frac (75939728547) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (303758914159 : Int) * 1099511627776 = (303758914159 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G028082P08LogPositive.lo = q11EdgeS003G028082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (75939728547 : Int) * 274877906944 = (75939728547 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G028082P08LogPositive.hi = q11EdgeS003G028082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G028082P08AtanMagnitude : Rat := ((222538471011186861191 : Rat) / 80918746130000000000)
def q11EdgeS003G028082P08AtanReduced : Rat := ((80918746130000000000 : Rat) / 222538471011186861191)
def q11EdgeS003G028082P08AtanRatio : Rat := ((101136513508813138809 : Rat) / 971072630174747444764)
def q11EdgeS003G028082P08AtanDown : Rat := ((114513342401 : Rat) / 1099511627776)
def q11EdgeS003G028082P08AtanUp : Rat := ((57256671201 : Rat) / 549755813888)
def q11EdgeS003G028082P08AtanIndex : Nat := 1
theorem q11EdgeS003G028082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G028082P08AtanArgument = q11EdgeS003G028082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G028082P08AtanArgument = N3.frac (222538471011186861191) (80918746130000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt5 : (0 : Int) * 80918746130000000000 ≤ (222538471011186861191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222538471011186861191 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G028082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G028082P08AtanMagnitude = N3.frac (222538471011186861191) (80918746130000000000) := rfl
  have hInt8 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (222538471011186861191 : Int) * 80918746130000000000 = (222538471011186861191 : Int) * 80918746130000000000 := rfl
  have hBridge11 : q11EdgeS003G028082P08AtanArgument = q11EdgeS003G028082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G028082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G028082P08AtanMagnitude = q11EdgeS003G028082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G028082P08AtanMagnitude = N3.frac (222538471011186861191) (80918746130000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt5 : (1 : Int) * 80918746130000000000 < (222538471011186861191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141619724881186861190 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G028082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (222538471011186861191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (222538471011186861191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 80918746130000000000 * (222538471011186861191 : Int) = (80918746130000000000 : Int) * 1 * (222538471011186861191 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G028082P08AtanMagnitude) = N3.frac (80918746130000000000) (222538471011186861191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G028082P08AtanReduced = N3.frac (80918746130000000000) (222538471011186861191) := rfl
  have hInt14 : (222538471011186861191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (222538471011186861191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (80918746130000000000 : Int) * 222538471011186861191 = (80918746130000000000 : Int) * 222538471011186861191 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G028082P08AtanMagnitude) = q11EdgeS003G028082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G028082P08AtanIndex_exact : atIdx q11EdgeS003G028082P08AtanReduced = q11EdgeS003G028082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G028082P08AtanReduced = N3.frac (80918746130000000000) (222538471011186861191) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (222538471011186861191 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222538471011186861190 rfl
  have hInt12 : (1 : Int) * 222538471011186861191 ≤ (80918746130000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 424811498028813138809 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G028082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (222538471011186861191 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222538471011186861190 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (80918746130000000000 : Int) * 8 < (3 : Int) * 222538471011186861191 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20265443993560583572 rfl
  have hBridge25 : q11EdgeS003G028082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G028082P08AtanIndex]
theorem q11EdgeS003G028082P08AtanRatio_exact : (q11EdgeS003G028082P08AtanReduced - (q11EdgeS003G028082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G028082P08AtanReduced * ((q11EdgeS003G028082P08AtanIndex : Rat) / 4)) = q11EdgeS003G028082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G028082P08AtanReduced = N3.frac (80918746130000000000) (222538471011186861191) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G028082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G028082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G028082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G028082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (222538471011186861191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (890153884044747444764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((80918746130000000000 : Int) * 4 - (1 : Int) * 222538471011186861191) * (890153884044747444764 : Int) = (101136513508813138809 : Int) * 222538471011186861191 * 4 := rfl
  have hBridge16 : (q11EdgeS003G028082P08AtanReduced - ((q11EdgeS003G028082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (101136513508813138809) (890153884044747444764) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (222538471011186861191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (222538471011186861191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80918746130000000000 : Int) * (1 : Int) * (222538471011186861191 : Int) = (20229686532500000000 : Int) * 222538471011186861191 * 4 := rfl
  have hBridge22 : (q11EdgeS003G028082P08AtanReduced * ((q11EdgeS003G028082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (20229686532500000000) (222538471011186861191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (222538471011186861191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (222538471011186861191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 222538471011186861191 + (20229686532500000000 : Int) * 1) * (222538471011186861191 : Int) = (242768157543686861191 : Int) * 1 * 222538471011186861191 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G028082P08AtanReduced * ((q11EdgeS003G028082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (242768157543686861191) (222538471011186861191) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (890153884044747444764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (222538471011186861191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (971072630174747444764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (242768157543686861191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (101136513508813138809 : Int) * 222538471011186861191 * (971072630174747444764 : Int) = (101136513508813138809 : Int) * 890153884044747444764 * (242768157543686861191 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G028082P08AtanReduced - ((q11EdgeS003G028082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082P08AtanReduced * ((q11EdgeS003G028082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (101136513508813138809) (971072630174747444764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G028082P08AtanRatio = N3.frac (101136513508813138809) (971072630174747444764) := rfl
  have hInt35 : (971072630174747444764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (971072630174747444764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (101136513508813138809 : Int) * 971072630174747444764 = (101136513508813138809 : Int) * 971072630174747444764 := rfl
  have hBridge38 : ((q11EdgeS003G028082P08AtanReduced - ((q11EdgeS003G028082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082P08AtanReduced * ((q11EdgeS003G028082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G028082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G028082P08AtanDown_exact : rdn q11EdgeS003G028082P08AtanRatio = q11EdgeS003G028082P08AtanDown := by
  have hBridge1 : q11EdgeS003G028082P08AtanRatio = N3.frac (101136513508813138809) (971072630174747444764) := rfl
  have hInt2 : 0 < (971072630174747444764 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (114513342401 : Int) * 971072630174747444764 ≤ (101136513508813138809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224048967739661320420 rfl
  have hInt4 : (101136513508813138809 : Int) * 1099511627776 < ((114513342401 : Int)+1) * 971072630174747444764 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 747023662435086124343 rfl
  have hBridge5 : (rdn q11EdgeS003G028082P08AtanRatio) = N3.frac (114513342401) 1099511627776 := root129_rdn_cert (114513342401 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082P08AtanDown = N3.frac (114513342401) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114513342401 : Int) * 1099511627776 = (114513342401 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G028082P08AtanRatio) = q11EdgeS003G028082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G028082P08AtanUp_exact : rup q11EdgeS003G028082P08AtanRatio = q11EdgeS003G028082P08AtanUp := by
  have hBridge1 : q11EdgeS003G028082P08AtanRatio = N3.frac (101136513508813138809) (971072630174747444764) := rfl
  have hInt2 : 0 < (971072630174747444764 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((114513342402 : Int)-1) * 971072630174747444764 < (101136513508813138809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 224048967739661320419 rfl
  have hInt4 : (101136513508813138809 : Int) * 1099511627776 ≤ (114513342402 : Int) * 971072630174747444764 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 747023662435086124344 rfl
  have hBridge5 : (rup q11EdgeS003G028082P08AtanRatio) = N3.frac (114513342402) 1099511627776 := root129_rup_cert (114513342402 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082P08AtanUp = N3.frac (57256671201) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114513342402 : Int) * 549755813888 = (57256671201 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G028082P08AtanRatio) = q11EdgeS003G028082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G028082P08AtanH0 : Rat := ((8915353382923473740840490058107304410142516166700688642160969223530350853693064884067953890048452620215846945253018733904453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G028082P08AtanH1 : Rat := ((2451132129296906747180970775622078467982619726937253687001012939831427396597220789963638773004585787 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G028082P08AtanH2 : Rat := ((1215017608261069173034057489852243445870230562267953953645564654511207393093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G028082P08AtanH3 : Rat := ((143478813443781305657264609883916050701554979414335 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G028082P08AtanH4 : Rat := ((13180164265470282941764727 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G028082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082P08AtanP1 : Rat := ((13113305587848664444801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G028082P08AtanP2 : Rat := ((171958783440303006980714644146243389575929601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G028082P08AtanP3 : Rat := ((2254948075767383807890125488482149306376437128376253432666126454401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G028082P08AtanP4 : Rat := ((29569823202269027657155127311591423239967229881985706641370560222211202683010483308019201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G028082P08AtanP5 : Rat := ((387758127830011529044447223780885770128966124244056715295656909177458530545799966256158003788438780087712624001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G028082P08AtanP6 : Rat := ((5084790824407026906364894472134463522462920413765825422231125282062262918460716382301140852098888287764114154328459961716847532268801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G028082P08AtanH6_exact : hsum (-q11EdgeS003G028082P08AtanDown ^ 2) 6 0 = q11EdgeS003G028082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G028082P08AtanDown = N3.frac (114513342401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114513342401 : Int) * (114513342401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13113305587848664444801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanDown) = N3.frac (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P08AtanDown ^ 2) = (q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanDown) := pow_two q11EdgeS003G028082P08AtanDown
  have hBridge8 : (q11EdgeS003G028082P08AtanDown ^ 2) = N3.frac (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P08AtanDown ^ 2)) = N3.frac (-13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G028082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G028082P08AtanH5_exact : hsum (-q11EdgeS003G028082P08AtanDown ^ 2) 5 1 = q11EdgeS003G028082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G028082P08AtanDown = N3.frac (114513342401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114513342401 : Int) * (114513342401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13113305587848664444801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanDown) = N3.frac (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P08AtanDown ^ 2) = (q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanDown) := pow_two q11EdgeS003G028082P08AtanDown
  have hBridge8 : (q11EdgeS003G028082P08AtanDown ^ 2) = N3.frac (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P08AtanDown ^ 2)) = N3.frac (-13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13113305587848664444801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P08AtanDown ^ 2)) * q11EdgeS003G028082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082P08AtanDown ^ 2)) * q11EdgeS003G028082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082P08AtanDown ^ 2)) * q11EdgeS003G028082P08AtanH6)) = q11EdgeS003G028082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P08AtanDown ^ 2) 5 0 q11EdgeS003G028082P08AtanH6 q11EdgeS003G028082P08AtanH5 q11EdgeS003G028082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8aa4a2801948daf0 : q11EdgeS003G028082P08AtanH4 = N3.frac (13180164265470282941764727) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G028082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P08AtanH4_exact : hsum (-q11EdgeS003G028082P08AtanDown ^ 2) 4 2 = q11EdgeS003G028082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G028082P08AtanDown = N3.frac (114513342401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114513342401 : Int) * (114513342401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13113305587848664444801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanDown) = N3.frac (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P08AtanDown ^ 2) = (q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanDown) := pow_two q11EdgeS003G028082P08AtanDown
  have hBridge8 : (q11EdgeS003G028082P08AtanDown ^ 2) = N3.frac (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P08AtanDown ^ 2)) = N3.frac (-13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P08AtanH4 = N3.frac (13180164265470282941764727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8aa4a2801948daf0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13113305587848664444801 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13113305587848664444801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P08AtanDown ^ 2)) * q11EdgeS003G028082P08AtanH5) = N3.frac (-13113305587848664444801) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13113305587848664444801 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13180164265470282941764727 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082P08AtanDown ^ 2)) * q11EdgeS003G028082P08AtanH5)) = N3.frac (13180164265470282941764727) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13180164265470282941764727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13180164265470282941764727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082P08AtanDown ^ 2)) * q11EdgeS003G028082P08AtanH5)) = q11EdgeS003G028082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P08AtanDown ^ 2) 4 1 q11EdgeS003G028082P08AtanH5 q11EdgeS003G028082P08AtanH4 q11EdgeS003G028082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9e42430a6bf0d979 : q11EdgeS003G028082P08AtanH3 = N3.frac (143478813443781305657264609883916050701554979414335) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G028082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P08AtanH3_exact : hsum (-q11EdgeS003G028082P08AtanDown ^ 2) 3 3 = q11EdgeS003G028082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G028082P08AtanDown = N3.frac (114513342401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114513342401 : Int) * (114513342401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13113305587848664444801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanDown) = N3.frac (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P08AtanDown ^ 2) = (q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanDown) := pow_two q11EdgeS003G028082P08AtanDown
  have hBridge8 : (q11EdgeS003G028082P08AtanDown ^ 2) = N3.frac (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P08AtanDown ^ 2)) = N3.frac (-13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P08AtanH3 = N3.frac (143478813443781305657264609883916050701554979414335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9e42430a6bf0d979
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P08AtanH4 = N3.frac (13180164265470282941764727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8aa4a2801948daf0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13113305587848664444801 : Int) * (13180164265470282941764727 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-172835521711154749271455507856566892054620334327 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P08AtanDown ^ 2)) * q11EdgeS003G028082P08AtanH4) = N3.frac (-172835521711154749271455507856566892054620334327) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-172835521711154749271455507856566892054620334327 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143478813443781305657264609883916050701554979414335 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082P08AtanDown ^ 2)) * q11EdgeS003G028082P08AtanH4)) = N3.frac (143478813443781305657264609883916050701554979414335) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143478813443781305657264609883916050701554979414335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143478813443781305657264609883916050701554979414335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082P08AtanDown ^ 2)) * q11EdgeS003G028082P08AtanH4)) = q11EdgeS003G028082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P08AtanDown ^ 2) 3 2 q11EdgeS003G028082P08AtanH4 q11EdgeS003G028082P08AtanH3 q11EdgeS003G028082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_15b4a1b12eb246ea : q11EdgeS003G028082P08AtanH2 = N3.frac (1215017608261069173034057489852243445870230562267953953645564654511207393093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G028082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P08AtanH2_exact : hsum (-q11EdgeS003G028082P08AtanDown ^ 2) 2 4 = q11EdgeS003G028082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G028082P08AtanDown = N3.frac (114513342401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114513342401 : Int) * (114513342401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13113305587848664444801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanDown) = N3.frac (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P08AtanDown ^ 2) = (q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanDown) := pow_two q11EdgeS003G028082P08AtanDown
  have hBridge8 : (q11EdgeS003G028082P08AtanDown ^ 2) = N3.frac (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P08AtanDown ^ 2)) = N3.frac (-13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P08AtanH2 = N3.frac (1215017608261069173034057489852243445870230562267953953645564654511207393093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_15b4a1b12eb246ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P08AtanH3 = N3.frac (143478813443781305657264609883916050701554979414335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9e42430a6bf0d979
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13113305587848664444801 : Int) * (143478813443781305657264609883916050701554979414335 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1881481526070233473433535632519817119643155653369996866541688596915622335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P08AtanDown ^ 2)) * q11EdgeS003G028082P08AtanH3) = N3.frac (-1881481526070233473433535632519817119643155653369996866541688596915622335) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1881481526070233473433535632519817119643155653369996866541688596915622335 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215017608261069173034057489852243445870230562267953953645564654511207393093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082P08AtanDown ^ 2)) * q11EdgeS003G028082P08AtanH3)) = N3.frac (1215017608261069173034057489852243445870230562267953953645564654511207393093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215017608261069173034057489852243445870230562267953953645564654511207393093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215017608261069173034057489852243445870230562267953953645564654511207393093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082P08AtanDown ^ 2)) * q11EdgeS003G028082P08AtanH3)) = q11EdgeS003G028082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P08AtanDown ^ 2) 2 3 q11EdgeS003G028082P08AtanH3 q11EdgeS003G028082P08AtanH2 q11EdgeS003G028082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2ffa7c8ae484692f : q11EdgeS003G028082P08AtanH1 = N3.frac (2451132129296906747180970775622078467982619726937253687001012939831427396597220789963638773004585787) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G028082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P08AtanH1_exact : hsum (-q11EdgeS003G028082P08AtanDown ^ 2) 1 5 = q11EdgeS003G028082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G028082P08AtanDown = N3.frac (114513342401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114513342401 : Int) * (114513342401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13113305587848664444801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanDown) = N3.frac (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P08AtanDown ^ 2) = (q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanDown) := pow_two q11EdgeS003G028082P08AtanDown
  have hBridge8 : (q11EdgeS003G028082P08AtanDown ^ 2) = N3.frac (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P08AtanDown ^ 2)) = N3.frac (-13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P08AtanH1 = N3.frac (2451132129296906747180970775622078467982619726937253687001012939831427396597220789963638773004585787) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2ffa7c8ae484692f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P08AtanH2 = N3.frac (1215017608261069173034057489852243445870230562267953953645564654511207393093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_15b4a1b12eb246ea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13113305587848664444801 : Int) * (1215017608261069173034057489852243445870230562267953953645564654511207393093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-15932897191744397985279295003754224383503996384680262287820117203236386679419045312882437407159493 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P08AtanDown ^ 2)) * q11EdgeS003G028082P08AtanH2) = N3.frac (-15932897191744397985279295003754224383503996384680262287820117203236386679419045312882437407159493) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-15932897191744397985279295003754224383503996384680262287820117203236386679419045312882437407159493 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2451132129296906747180970775622078467982619726937253687001012939831427396597220789963638773004585787 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082P08AtanDown ^ 2)) * q11EdgeS003G028082P08AtanH2)) = N3.frac (2451132129296906747180970775622078467982619726937253687001012939831427396597220789963638773004585787) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2451132129296906747180970775622078467982619726937253687001012939831427396597220789963638773004585787 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2451132129296906747180970775622078467982619726937253687001012939831427396597220789963638773004585787 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082P08AtanDown ^ 2)) * q11EdgeS003G028082P08AtanH2)) = q11EdgeS003G028082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P08AtanDown ^ 2) 1 4 q11EdgeS003G028082P08AtanH2 q11EdgeS003G028082P08AtanH1 q11EdgeS003G028082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3429c565131db385 : q11EdgeS003G028082P08AtanH0 = N3.frac (8915353382923473740840490058107304410142516166700688642160969223530350853693064884067953890048452620215846945253018733904453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G028082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P08AtanH0_exact : hsum (-q11EdgeS003G028082P08AtanDown ^ 2) 0 6 = q11EdgeS003G028082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G028082P08AtanDown = N3.frac (114513342401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114513342401 : Int) * (114513342401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13113305587848664444801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanDown) = N3.frac (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P08AtanDown ^ 2) = (q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanDown) := pow_two q11EdgeS003G028082P08AtanDown
  have hBridge8 : (q11EdgeS003G028082P08AtanDown ^ 2) = N3.frac (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P08AtanDown ^ 2)) = N3.frac (-13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P08AtanH0 = N3.frac (8915353382923473740840490058107304410142516166700688642160969223530350853693064884067953890048452620215846945253018733904453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3429c565131db385
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P08AtanH1 = N3.frac (2451132129296906747180970775622078467982619726937253687001012939831427396597220789963638773004585787) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2ffa7c8ae484692f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13113305587848664444801 : Int) * (2451132129296906747180970775622078467982619726937253687001012939831427396597220789963638773004585787 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-32142444647664522317269872883131734409914405452570829797265446882993156595289855323767259067224965709557545632551330643387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P08AtanDown ^ 2)) * q11EdgeS003G028082P08AtanH1) = N3.frac (-32142444647664522317269872883131734409914405452570829797265446882993156595289855323767259067224965709557545632551330643387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-32142444647664522317269872883131734409914405452570829797265446882993156595289855323767259067224965709557545632551330643387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8915353382923473740840490058107304410142516166700688642160969223530350853693064884067953890048452620215846945253018733904453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082P08AtanDown ^ 2)) * q11EdgeS003G028082P08AtanH1)) = N3.frac (8915353382923473740840490058107304410142516166700688642160969223530350853693064884067953890048452620215846945253018733904453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8915353382923473740840490058107304410142516166700688642160969223530350853693064884067953890048452620215846945253018733904453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8915353382923473740840490058107304410142516166700688642160969223530350853693064884067953890048452620215846945253018733904453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082P08AtanDown ^ 2)) * q11EdgeS003G028082P08AtanH1)) = q11EdgeS003G028082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P08AtanDown ^ 2) 0 5 q11EdgeS003G028082P08AtanH1 q11EdgeS003G028082P08AtanH0 q11EdgeS003G028082P08AtanH1_exact hBridge33
theorem q11EdgeS003G028082P08AtanP0_exact : (q11EdgeS003G028082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G028082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G028082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d2f38b570738d5bc : q11EdgeS003G028082P08AtanP1 = N3.frac (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G028082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P08AtanP1_exact : (q11EdgeS003G028082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G028082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G028082P08AtanP1 = N3.frac (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d2f38b570738d5bc
  have hBridge2 : q11EdgeS003G028082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082P08AtanDown = N3.frac (114513342401) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114513342401 : Int) * (114513342401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13113305587848664444801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanDown) = N3.frac (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P08AtanDown ^ 2) = (q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanDown) := pow_two q11EdgeS003G028082P08AtanDown
  have hBridge10 : (q11EdgeS003G028082P08AtanDown ^ 2) = N3.frac (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13113305587848664444801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13113305587848664444801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P08AtanP0 * (q11EdgeS003G028082P08AtanDown ^ 2)) = N3.frac (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13113305587848664444801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13113305587848664444801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P08AtanP0 * (q11EdgeS003G028082P08AtanDown ^ 2)) = q11EdgeS003G028082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P08AtanDown ^ 2) 0 q11EdgeS003G028082P08AtanP0 q11EdgeS003G028082P08AtanP1 q11EdgeS003G028082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_df31400bc4e8d626 : q11EdgeS003G028082P08AtanP2 = N3.frac (171958783440303006980714644146243389575929601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G028082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P08AtanP2_exact : (q11EdgeS003G028082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G028082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G028082P08AtanP2 = N3.frac (171958783440303006980714644146243389575929601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_df31400bc4e8d626
  have hBridge2 : q11EdgeS003G028082P08AtanP1 = N3.frac (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d2f38b570738d5bc
  have hBridge3 : q11EdgeS003G028082P08AtanDown = N3.frac (114513342401) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114513342401 : Int) * (114513342401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13113305587848664444801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanDown) = N3.frac (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P08AtanDown ^ 2) = (q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanDown) := pow_two q11EdgeS003G028082P08AtanDown
  have hBridge10 : (q11EdgeS003G028082P08AtanDown ^ 2) = N3.frac (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13113305587848664444801 : Int) * (13113305587848664444801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (171958783440303006980714644146243389575929601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P08AtanP1 * (q11EdgeS003G028082P08AtanDown ^ 2)) = N3.frac (171958783440303006980714644146243389575929601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (171958783440303006980714644146243389575929601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (171958783440303006980714644146243389575929601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P08AtanP1 * (q11EdgeS003G028082P08AtanDown ^ 2)) = q11EdgeS003G028082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P08AtanDown ^ 2) 1 q11EdgeS003G028082P08AtanP1 q11EdgeS003G028082P08AtanP2 q11EdgeS003G028082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c1a2d8d4324145fb : q11EdgeS003G028082P08AtanP3 = N3.frac (2254948075767383807890125488482149306376437128376253432666126454401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G028082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P08AtanP3_exact : (q11EdgeS003G028082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G028082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G028082P08AtanP3 = N3.frac (2254948075767383807890125488482149306376437128376253432666126454401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c1a2d8d4324145fb
  have hBridge2 : q11EdgeS003G028082P08AtanP2 = N3.frac (171958783440303006980714644146243389575929601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_df31400bc4e8d626
  have hBridge3 : q11EdgeS003G028082P08AtanDown = N3.frac (114513342401) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114513342401 : Int) * (114513342401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13113305587848664444801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanDown) = N3.frac (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P08AtanDown ^ 2) = (q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanDown) := pow_two q11EdgeS003G028082P08AtanDown
  have hBridge10 : (q11EdgeS003G028082P08AtanDown ^ 2) = N3.frac (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (171958783440303006980714644146243389575929601 : Int) * (13113305587848664444801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2254948075767383807890125488482149306376437128376253432666126454401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P08AtanP2 * (q11EdgeS003G028082P08AtanDown ^ 2)) = N3.frac (2254948075767383807890125488482149306376437128376253432666126454401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2254948075767383807890125488482149306376437128376253432666126454401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2254948075767383807890125488482149306376437128376253432666126454401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P08AtanP2 * (q11EdgeS003G028082P08AtanDown ^ 2)) = q11EdgeS003G028082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P08AtanDown ^ 2) 2 q11EdgeS003G028082P08AtanP2 q11EdgeS003G028082P08AtanP3 q11EdgeS003G028082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a569078a169c4865 : q11EdgeS003G028082P08AtanP4 = N3.frac (29569823202269027657155127311591423239967229881985706641370560222211202683010483308019201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G028082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P08AtanP4_exact : (q11EdgeS003G028082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G028082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G028082P08AtanP4 = N3.frac (29569823202269027657155127311591423239967229881985706641370560222211202683010483308019201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a569078a169c4865
  have hBridge2 : q11EdgeS003G028082P08AtanP3 = N3.frac (2254948075767383807890125488482149306376437128376253432666126454401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c1a2d8d4324145fb
  have hBridge3 : q11EdgeS003G028082P08AtanDown = N3.frac (114513342401) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114513342401 : Int) * (114513342401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13113305587848664444801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanDown) = N3.frac (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P08AtanDown ^ 2) = (q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanDown) := pow_two q11EdgeS003G028082P08AtanDown
  have hBridge10 : (q11EdgeS003G028082P08AtanDown ^ 2) = N3.frac (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2254948075767383807890125488482149306376437128376253432666126454401 : Int) * (13113305587848664444801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (29569823202269027657155127311591423239967229881985706641370560222211202683010483308019201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P08AtanP3 * (q11EdgeS003G028082P08AtanDown ^ 2)) = N3.frac (29569823202269027657155127311591423239967229881985706641370560222211202683010483308019201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29569823202269027657155127311591423239967229881985706641370560222211202683010483308019201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (29569823202269027657155127311591423239967229881985706641370560222211202683010483308019201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P08AtanP3 * (q11EdgeS003G028082P08AtanDown ^ 2)) = q11EdgeS003G028082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P08AtanDown ^ 2) 3 q11EdgeS003G028082P08AtanP3 q11EdgeS003G028082P08AtanP4 q11EdgeS003G028082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f17ca9c2433c2a69 : q11EdgeS003G028082P08AtanP5 = N3.frac (387758127830011529044447223780885770128966124244056715295656909177458530545799966256158003788438780087712624001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G028082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P08AtanP5_exact : (q11EdgeS003G028082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G028082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G028082P08AtanP5 = N3.frac (387758127830011529044447223780885770128966124244056715295656909177458530545799966256158003788438780087712624001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f17ca9c2433c2a69
  have hBridge2 : q11EdgeS003G028082P08AtanP4 = N3.frac (29569823202269027657155127311591423239967229881985706641370560222211202683010483308019201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a569078a169c4865
  have hBridge3 : q11EdgeS003G028082P08AtanDown = N3.frac (114513342401) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114513342401 : Int) * (114513342401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13113305587848664444801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanDown) = N3.frac (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P08AtanDown ^ 2) = (q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanDown) := pow_two q11EdgeS003G028082P08AtanDown
  have hBridge10 : (q11EdgeS003G028082P08AtanDown ^ 2) = N3.frac (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29569823202269027657155127311591423239967229881985706641370560222211202683010483308019201 : Int) * (13113305587848664444801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (387758127830011529044447223780885770128966124244056715295656909177458530545799966256158003788438780087712624001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P08AtanP4 * (q11EdgeS003G028082P08AtanDown ^ 2)) = N3.frac (387758127830011529044447223780885770128966124244056715295656909177458530545799966256158003788438780087712624001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (387758127830011529044447223780885770128966124244056715295656909177458530545799966256158003788438780087712624001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (387758127830011529044447223780885770128966124244056715295656909177458530545799966256158003788438780087712624001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P08AtanP4 * (q11EdgeS003G028082P08AtanDown ^ 2)) = q11EdgeS003G028082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P08AtanDown ^ 2) 4 q11EdgeS003G028082P08AtanP4 q11EdgeS003G028082P08AtanP5 q11EdgeS003G028082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e9d76077168ac437 : q11EdgeS003G028082P08AtanP6 = N3.frac (5084790824407026906364894472134463522462920413765825422231125282062262918460716382301140852098888287764114154328459961716847532268801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G028082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P08AtanP6_exact : (q11EdgeS003G028082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G028082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G028082P08AtanP6 = N3.frac (5084790824407026906364894472134463522462920413765825422231125282062262918460716382301140852098888287764114154328459961716847532268801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e9d76077168ac437
  have hBridge2 : q11EdgeS003G028082P08AtanP5 = N3.frac (387758127830011529044447223780885770128966124244056715295656909177458530545799966256158003788438780087712624001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f17ca9c2433c2a69
  have hBridge3 : q11EdgeS003G028082P08AtanDown = N3.frac (114513342401) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114513342401 : Int) * (114513342401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13113305587848664444801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanDown) = N3.frac (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P08AtanDown ^ 2) = (q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanDown) := pow_two q11EdgeS003G028082P08AtanDown
  have hBridge10 : (q11EdgeS003G028082P08AtanDown ^ 2) = N3.frac (13113305587848664444801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (387758127830011529044447223780885770128966124244056715295656909177458530545799966256158003788438780087712624001 : Int) * (13113305587848664444801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5084790824407026906364894472134463522462920413765825422231125282062262918460716382301140852098888287764114154328459961716847532268801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P08AtanP5 * (q11EdgeS003G028082P08AtanDown ^ 2)) = N3.frac (5084790824407026906364894472134463522462920413765825422231125282062262918460716382301140852098888287764114154328459961716847532268801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5084790824407026906364894472134463522462920413765825422231125282062262918460716382301140852098888287764114154328459961716847532268801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5084790824407026906364894472134463522462920413765825422231125282062262918460716382301140852098888287764114154328459961716847532268801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P08AtanP5 * (q11EdgeS003G028082P08AtanDown ^ 2)) = q11EdgeS003G028082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P08AtanDown ^ 2) 5 q11EdgeS003G028082P08AtanP5 q11EdgeS003G028082P08AtanP6 q11EdgeS003G028082P08AtanP5_exact hBridge19
def q11EdgeS003G028082P08AtanSeries : QI := ⟨((16044923790434810851809826098094149709710039985777251624243600305649321247930304895091220808260506334425857820114614965006146688450646806465302651412804589084599 : Rat) / (45045 * 2 ^ 520)), ((16044923790579465190660309567790372308609724160224092697433908022563401791876845127732046413102378132710069865190986060835034653637250908472758145324035757285449 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G028082P08AtanShifted : QI := ⟨((5142370619175829562333050866984335004538357156564973895949067656355658320961202259407945860628167231760367010982789400286236774285619808083098787737684495596340059442915003399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((5142370619189624875134384130409857419080654891392154990181837568122572282001004223133974150188296322560850022618566522426915206514970218283002052151582811447683919792987223033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G028082P08AtanPositive : QI := ⟨((18019002359270872054838584497455541037848777922539771567705944758550044872183697429474631797511591028925826803379286571983314008944761877124101719827032132695800999939158789127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18019002359284667367713642700847404307658447722313752263844513990798963759944636823038605260501244402388668265669473870503423286517375259023310079901485152312188452051862729721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G028082P08AtanValue : QI := ⟨((335912491485 : Rat) / 274877906944), ((671824982971 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_6ea57043fa245bee : q11EdgeS003G028082P08AtanSeries.lo = N3.frac (16044923790434810851809826098094149709710039985777251624243600305649321247930304895091220808260506334425857820114614965006146688450646806465302651412804589084599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db67b061ca1393b8 : q11EdgeS003G028082P08AtanSeries.hi = N3.frac (16044923790579465190660309567790372308609724160224092697433908022563401791876845127732046413102378132710069865190986060835034653637250908472758145324035757285449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P08AtanSeries_exact : atser q11EdgeS003G028082P08AtanRatio = q11EdgeS003G028082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G028082P08AtanRatio q11EdgeS003G028082P08AtanDown q11EdgeS003G028082P08AtanUp q11EdgeS003G028082P08AtanH0 q11EdgeS003G028082P08AtanP6 q11EdgeS003G028082P08AtanSeries
    q11EdgeS003G028082P08AtanDown_exact q11EdgeS003G028082P08AtanUp_exact q11EdgeS003G028082P08AtanH0_exact q11EdgeS003G028082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P08AtanDown = N3.frac (114513342401) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G028082P08AtanUp = N3.frac (57256671201) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G028082P08AtanH0 = N3.frac (8915353382923473740840490058107304410142516166700688642160969223530350853693064884067953890048452620215846945253018733904453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3429c565131db385
  have hBridge7 : q11EdgeS003G028082P08AtanP6 = N3.frac (5084790824407026906364894472134463522462920413765825422231125282062262918460716382301140852098888287764114154328459961716847532268801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e9d76077168ac437
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (114513342401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114513342401 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G028082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (114513342401 : Int) * (8915353382923473740840490058107304410142516166700688642160969223530350853693064884067953890048452620215846945253018733904453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1020926914564629414865199375548678135917787291005073952962270833252154173324616594428382973562598361379002895767968835854468134007611653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanH0) = N3.frac (1020926914564629414865199375548678135917787291005073952962270833252154173324616594428382973562598361379002895767968835854468134007611653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (114513342401 : Int) * (5084790824407026906364894472134463522462920413765825422231125282062262918460716382301140852098888287764114154328459961716847532268801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (582276392712784939918982926933765974660240960167978560408343246784323616982577558954200558689328894008180622875065491815100713273009105282731201 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanP6) = N3.frac (582276392712784939918982926933765974660240960167978560408343246784323616982577558954200558689328894008180622875065491815100713273009105282731201) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (582276392712784939918982926933765974660240960167978560408343246784323616982577558954200558689328894008180622875065491815100713273009105282731201 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (582276392712784939918982926933765974660240960167978560408343246784323616982577558954200558689328894008180622875065491815100713273009105282731201 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanP6) / (13 : Rat)) = N3.frac (582276392712784939918982926933765974660240960167978560408343246784323616982577558954200558689328894008180622875065491815100713273009105282731201) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1020926914564629414865199375548678135917787291005073952962270833252154173324616594428382973562598361379002895767968835854468134007611653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (582276392712784939918982926933765974660240960167978560408343246784323616982577558954200558689328894008180622875065491815100713273009105282731201 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16044923790434810851809826098094149709710039985777251624243600305649321247930304895091220808260506334425857820114614965006146688450646806465302651412804589084599 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanH0) - ((q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanP6) / (13 : Rat))) = N3.frac (16044923790434810851809826098094149709710039985777251624243600305649321247930304895091220808260506334425857820114614965006146688450646806465302651412804589084599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1020926914564629414865199375548678135917787291005073952962270833252154173324616594428382973562598361379002895767968835854468134007611653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (582276392712784939918982926933765974660240960167978560408343246784323616982577558954200558689328894008180622875065491815100713273009105282731201 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16044923790438846027211325697727788261393690983981647094097564397072951066630520257756910070744058944297574869350091656722670892308925454408284604512413916307529 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanH0) + ((q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanP6) / (13 : Rat))) = N3.frac (16044923790438846027211325697727788261393690983981647094097564397072951066630520257756910070744058944297574869350091656722670892308925454408284604512413916307529) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((57256671201 : Int) * 1099511627776 - (114513342401 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G028082P08AtanUp - q11EdgeS003G028082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((16044923790438846027211325697727788261393690983981647094097564397072951066630520257756910070744058944297574869350091656722670892308925454408284604512413916307529 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16044923790579465190660309567790372308609724160224092697433908022563401791876845127732046413102378132710069865190986060835034653637250908472758145324035757285449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanH0) + ((q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G028082P08AtanUp - q11EdgeS003G028082P08AtanDown)) = N3.frac (16044923790579465190660309567790372308609724160224092697433908022563401791876845127732046413102378132710069865190986060835034653637250908472758145324035757285449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G028082P08AtanSeries.lo = N3.frac (16044923790434810851809826098094149709710039985777251624243600305649321247930304895091220808260506334425857820114614965006146688450646806465302651412804589084599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ea57043fa245bee
  have hBridge52 : q11EdgeS003G028082P08AtanSeries.hi = N3.frac (16044923790579465190660309567790372308609724160224092697433908022563401791876845127732046413102378132710069865190986060835034653637250908472758145324035757285449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db67b061ca1393b8
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (16044923790434810851809826098094149709710039985777251624243600305649321247930304895091220808260506334425857820114614965006146688450646806465302651412804589084599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16044923790434810851809826098094149709710039985777251624243600305649321247930304895091220808260506334425857820114614965006146688450646806465302651412804589084599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanH0) - ((q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanP6) / (13 : Rat))) = q11EdgeS003G028082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (16044923790579465190660309567790372308609724160224092697433908022563401791876845127732046413102378132710069865190986060835034653637250908472758145324035757285449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16044923790579465190660309567790372308609724160224092697433908022563401791876845127732046413102378132710069865190986060835034653637250908472758145324035757285449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanH0) + ((q11EdgeS003G028082P08AtanDown * q11EdgeS003G028082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G028082P08AtanUp - q11EdgeS003G028082P08AtanDown)) = q11EdgeS003G028082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_495e71327c140346 : q11EdgeS003G028082P08AtanShifted.lo = N3.frac (5142370619175829562333050866984335004538357156564973895949067656355658320961202259407945860628167231760367010982789400286236774285619808083098787737684495596340059442915003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4b9a6d1eeff69cbc : q11EdgeS003G028082P08AtanShifted.hi = N3.frac (5142370619189624875134384130409857419080654891392154990181837568122572282001004223133974150188296322560850022618566522426915206514970218283002052151582811447683919792987223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P08AtanShifted_exact : atanS q11EdgeS003G028082P08AtanReduced = q11EdgeS003G028082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G028082P08AtanReduced q11EdgeS003G028082P08AtanRatio q11EdgeS003G028082P08AtanIndex q11EdgeS003G028082P08AtanSeries q11EdgeS003G028082P08AtanShifted
    q11EdgeS003G028082P08AtanIndex_exact q11EdgeS003G028082P08AtanRatio_exact q11EdgeS003G028082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G028082P08AtanSeries.lo = N3.frac (16044923790434810851809826098094149709710039985777251624243600305649321247930304895091220808260506334425857820114614965006146688450646806465302651412804589084599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ea57043fa245bee
  have hBridge9 : q11EdgeS003G028082P08AtanSeries.hi = N3.frac (16044923790579465190660309567790372308609724160224092697433908022563401791876845127732046413102378132710069865190986060835034653637250908472758145324035757285449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db67b061ca1393b8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16044923790434810851809826098094149709710039985777251624243600305649321247930304895091220808260506334425857820114614965006146688450646806465302651412804589084599 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5142370619175829562333050866984335004538357156564973895949067656355658320961202259407945860628167231760367010982789400286236774285619808083098787737684495596340059442915003399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G028082P08AtanSeries.lo) = N3.frac (5142370619175829562333050866984335004538357156564973895949067656355658320961202259407945860628167231760367010982789400286236774285619808083098787737684495596340059442915003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16044923790579465190660309567790372308609724160224092697433908022563401791876845127732046413102378132710069865190986060835034653637250908472758145324035757285449 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5142370619189624875134384130409857419080654891392154990181837568122572282001004223133974150188296322560850022618566522426915206514970218283002052151582811447683919792987223033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G028082P08AtanSeries.hi) = N3.frac (5142370619189624875134384130409857419080654891392154990181837568122572282001004223133974150188296322560850022618566522426915206514970218283002052151582811447683919792987223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G028082P08AtanShifted.lo = N3.frac (5142370619175829562333050866984335004538357156564973895949067656355658320961202259407945860628167231760367010982789400286236774285619808083098787737684495596340059442915003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_495e71327c140346
  have hBridge21 : q11EdgeS003G028082P08AtanShifted.hi = N3.frac (5142370619189624875134384130409857419080654891392154990181837568122572282001004223133974150188296322560850022618566522426915206514970218283002052151582811447683919792987223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b9a6d1eeff69cbc
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5142370619175829562333050866984335004538357156564973895949067656355658320961202259407945860628167231760367010982789400286236774285619808083098787737684495596340059442915003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5142370619175829562333050866984335004538357156564973895949067656355658320961202259407945860628167231760367010982789400286236774285619808083098787737684495596340059442915003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G028082P08AtanSeries.lo) = q11EdgeS003G028082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (5142370619189624875134384130409857419080654891392154990181837568122572282001004223133974150188296322560850022618566522426915206514970218283002052151582811447683919792987223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5142370619189624875134384130409857419080654891392154990181837568122572282001004223133974150188296322560850022618566522426915206514970218283002052151582811447683919792987223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G028082P08AtanSeries.hi) = q11EdgeS003G028082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G028082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c245afc000a4df26 : q11EdgeS003G028082P08AtanPositive.lo = N3.frac (18019002359270872054838584497455541037848777922539771567705944758550044872183697429474631797511591028925826803379286571983314008944761877124101719827032132695800999939158789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2bde32f9c126fda3 : q11EdgeS003G028082P08AtanPositive.hi = N3.frac (18019002359284667367713642700847404307658447722313752263844513990798963759944636823038605260501244402388668265669473870503423286517375259023310079901485152312188452051862729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P08AtanPositive_exact : atanP q11EdgeS003G028082P08AtanMagnitude = q11EdgeS003G028082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G028082P08AtanMagnitude q11EdgeS003G028082P08AtanReduced q11EdgeS003G028082P08AtanShifted q11EdgeS003G028082P08AtanPositive
    q11EdgeS003G028082P08AtanReduced_exact q11EdgeS003G028082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P08AtanMagnitude = N3.frac (222538471011186861191) (80918746130000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt7 : (1 : Int) * 80918746130000000000 < (222538471011186861191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141619724881186861190 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G028082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G028082P08AtanShifted.lo = N3.frac (5142370619175829562333050866984335004538357156564973895949067656355658320961202259407945860628167231760367010982789400286236774285619808083098787737684495596340059442915003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_495e71327c140346
  have hBridge24 : q11EdgeS003G028082P08AtanShifted.hi = N3.frac (5142370619189624875134384130409857419080654891392154990181837568122572282001004223133974150188296322560850022618566522426915206514970218283002052151582811447683919792987223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b9a6d1eeff69cbc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5142370619189624875134384130409857419080654891392154990181837568122572282001004223133974150188296322560850022618566522426915206514970218283002052151582811447683919792987223033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18019002359270872054838584497455541037848777922539771567705944758550044872183697429474631797511591028925826803379286571983314008944761877124101719827032132695800999939158789127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G028082P08AtanShifted.hi) = N3.frac (18019002359270872054838584497455541037848777922539771567705944758550044872183697429474631797511591028925826803379286571983314008944761877124101719827032132695800999939158789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5142370619175829562333050866984335004538357156564973895949067656355658320961202259407945860628167231760367010982789400286236774285619808083098787737684495596340059442915003399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18019002359284667367713642700847404307658447722313752263844513990798963759944636823038605260501244402388668265669473870503423286517375259023310079901485152312188452051862729721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G028082P08AtanShifted.lo) = N3.frac (18019002359284667367713642700847404307658447722313752263844513990798963759944636823038605260501244402388668265669473870503423286517375259023310079901485152312188452051862729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G028082P08AtanPositive.lo = N3.frac (18019002359270872054838584497455541037848777922539771567705944758550044872183697429474631797511591028925826803379286571983314008944761877124101719827032132695800999939158789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c245afc000a4df26
  have hBridge46 : q11EdgeS003G028082P08AtanPositive.hi = N3.frac (18019002359284667367713642700847404307658447722313752263844513990798963759944636823038605260501244402388668265669473870503423286517375259023310079901485152312188452051862729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bde32f9c126fda3
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18019002359270872054838584497455541037848777922539771567705944758550044872183697429474631797511591028925826803379286571983314008944761877124101719827032132695800999939158789127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18019002359270872054838584497455541037848777922539771567705944758550044872183697429474631797511591028925826803379286571983314008944761877124101719827032132695800999939158789127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G028082P08AtanShifted.hi) = q11EdgeS003G028082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18019002359284667367713642700847404307658447722313752263844513990798963759944636823038605260501244402388668265669473870503423286517375259023310079901485152312188452051862729721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18019002359284667367713642700847404307658447722313752263844513990798963759944636823038605260501244402388668265669473870503423286517375259023310079901485152312188452051862729721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G028082P08AtanShifted.lo) = q11EdgeS003G028082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G028082P08AtanValue_exact : atanI q11EdgeS003G028082P08AtanArgument = q11EdgeS003G028082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G028082P08AtanArgument q11EdgeS003G028082P08AtanMagnitude q11EdgeS003G028082P08AtanPositive q11EdgeS003G028082P08AtanValue
    q11EdgeS003G028082P08AtanMagnitude_exact q11EdgeS003G028082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P08AtanArgument = N3.frac (222538471011186861191) (80918746130000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt7 : (0 : Int) * 80918746130000000000 ≤ (222538471011186861191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222538471011186861191 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G028082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082P08AtanPositive.lo = N3.frac (18019002359270872054838584497455541037848777922539771567705944758550044872183697429474631797511591028925826803379286571983314008944761877124101719827032132695800999939158789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c245afc000a4df26
  have hBridge10 : q11EdgeS003G028082P08AtanPositive.hi = N3.frac (18019002359284667367713642700847404307658447722313752263844513990798963759944636823038605260501244402388668265669473870503423286517375259023310079901485152312188452051862729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bde32f9c126fda3
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1343649965940 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18019002359270872054838584497455541037848777922539771567705944758550044872183697429474631797511591028925826803379286571983314008944761877124101719827032132695800999939158789127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1013912231613045914110254169315028119823042153866019622460731338999946435746419806337437839504956938070169836057441491245452503908012633745906853900168003272957197164899991552 rfl
  have hInt13 : (18019002359270872054838584497455541037848777922539771567705944758550044872183697429474631797511591028925826803379286571983314008944761877124101719827032132695800999939158789127 : Int) * 1099511627776 < ((1343649965940 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13731075761655125139364158820044892261336821942534965721766754628589088250158436726134252291377078337815999232595152848615566628202928119262811498626176188727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G028082P08AtanPositive.lo) = N3.frac (1343649965940) 1099511627776 := root129_rdn_cert (1343649965940 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1343649965942 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18019002359284667367713642700847404307658447722313752263844513990798963759944636823038605260501244402388668265669473870503423286517375259023310079901485152312188452051862729721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1437031153279330582765509362011026993220690159984928483912644869632828318248323556087219810761379715091958235170234804647982942115990231986556652626450368413317128443444330495 rfl
  have hInt17 : (18019002359284667367713642700847404307658447722313752263844513990798963759944636823038605260501244402388668265669473870503423286517375259023310079901485152312188452051862729721 : Int) * 1099511627776 ≤ (1343649965942 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13307956839988840470708903627348893387939173936416056860314841097956206367656532976384470320120655560794210833482359535213036189994950521022161699899893823586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G028082P08AtanPositive.hi) = N3.frac (1343649965942) 1099511627776 := root129_rup_cert (1343649965942 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G028082P08AtanValue.lo = N3.frac (335912491485) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G028082P08AtanValue.hi = N3.frac (671824982971) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1343649965940 : Int) * 274877906944 = (335912491485 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G028082P08AtanPositive.lo) = q11EdgeS003G028082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1343649965942 : Int) * 549755813888 = (671824982971 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G028082P08AtanPositive.hi) = q11EdgeS003G028082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G028082P08 : EV := ⟨⟨((-495328885967 : Rat) / 1099511627776), ((-495328885949 : Rat) / 1099511627776)⟩, ⟨((303758914159 : Rat) / 2199023255552), ((75939728547 : Rat) / 549755813888)⟩, ⟨((335912491485 : Rat) / 274877906944), ((671824982971 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G028082P08AtU_exact : edge q11EdgeS003G028082P08U q11EdgeS003G028082Y = q11EdgeS003G028082P08 := by
  refine q11Edge082_exact q11EdgeS003G028082P08U q11EdgeS003G028082Y q11EdgeS003G028082P08LogArgument q11EdgeS003G028082P08AtanArgument q11EdgeS003G028082P08LogValue q11EdgeS003G028082P08AtanValue q11EdgeS003G028082P08
    q11EdgeS003G028082P08LogArgument_exact q11EdgeS003G028082P08AtanArgument_exact q11EdgeS003G028082P08LogValue_exact q11EdgeS003G028082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P08U = N3.frac (222538471011186861191) (206243057412379045000) := rfl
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
  have hInt18 : (0 : Int) * 206243057412379045000 ≤ (222538471011186861191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222538471011186861191 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G028082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (41248611482475809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41248611482475808 rfl
  have hInt22 : (0 : Int) * 41248611482475809 ≤ (16183749226000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16183749226000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G028082P08LogValue.lo = N3.frac (303758914159) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G028082P08LogValue.hi = N3.frac (75939728547) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (303758914159 : Int) * (2199023255552 : Int) = (303758914159 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P08LogValue.lo) = N3.frac (303758914159) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (75939728547 : Int) * (549755813888 : Int) = (75939728547 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P08LogValue.hi) = N3.frac (75939728547) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G028082P08AtanValue.lo = N3.frac (335912491485) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G028082P08AtanValue.hi = N3.frac (671824982971) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((303758914159 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1895264341393 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1895264341393) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (453533279545967812521324707840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (222538471011186861191 : Int) * (-1895264341393 : Int) * (453533279545967812521324707840000 : Int) = (-421769228695622289210415526579063 : Int) * 206243057412379045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P08LogValue.lo) - (1 : Rat))) = N3.frac (-421769228695622289210415526579063) (453533279545967812521324707840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (88580718661321838383071232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16183749226000000 : Int) * (335912491485 : Int) * (88580718661321838383071232 : Int) = (42471277531828908911015625 : Int) * 41248611482475809 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G028082Y * q11EdgeS003G028082P08AtanValue.lo) = N3.frac (42471277531828908911015625) (88580718661321838383071232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (453533279545967812521324707840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (88580718661321838383071232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (453533279545967812521324707840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-421769228695622289210415526579063 : Int) * 88580718661321838383071232 + (42471277531828908911015625 : Int) * 453533279545967812521324707840000) * (453533279545967812521324707840000 : Int) = (-204316287732658275586015526579063 : Int) * 453533279545967812521324707840000 * 88580718661321838383071232 := rfl
  have hBridge57 : ((q11EdgeS003G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P08AtanValue.lo)) = N3.frac (-204316287732658275586015526579063) (453533279545967812521324707840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((75939728547 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-473816085341 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P08LogValue.hi) - (1 : Rat)) = N3.frac (-473816085341) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (113383319886491953130331176960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (222538471011186861191 : Int) * (-473816085341 : Int) * (113383319886491953130331176960000 : Int) = (-105442307172292168387772776901131 : Int) * 206243057412379045000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P08LogValue.hi) - (1 : Rat))) = N3.frac (-105442307172292168387772776901131) (113383319886491953130331176960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (177161437322643676766142464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16183749226000000 : Int) * (671824982971 : Int) * (177161437322643676766142464 : Int) = (84942555063784253362859375 : Int) * 41248611482475809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G028082Y * q11EdgeS003G028082P08AtanValue.hi) = N3.frac (84942555063784253362859375) (177161437322643676766142464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (113383319886491953130331176960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (177161437322643676766142464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (113383319886491953130331176960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-105442307172292168387772776901131 : Int) * 177161437322643676766142464 + (84942555063784253362859375 : Int) * 113383319886491953130331176960000) * (113383319886491953130331176960000 : Int) = (-51079071931470246235542776901131 : Int) * 113383319886491953130331176960000 * 177161437322643676766142464 := rfl
  have hBridge77 : ((q11EdgeS003G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P08AtanValue.hi)) = N3.frac (-51079071931470246235542776901131) (113383319886491953130331176960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (453533279545967812521324707840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-495328885967 : Int) * 453533279545967812521324707840000 ≤ (-204316287732658275586015526579063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 379543237890549034503598990426112 rfl
  have hInt80 : (-204316287732658275586015526579063 : Int) * 1099511627776 < ((-495328885967 : Int)+1) * 453533279545967812521324707840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73990041655418778017725717413887 rfl
  have hBridge81 : (rdn ((q11EdgeS003G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P08AtanValue.lo))) = N3.frac (-495328885967) 1099511627776 := root129_rdn_cert (-495328885967 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (113383319886491953130331176960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-495328885949 : Int)-1) * 113383319886491953130331176960000 < (-51079071931470246235542776901131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30296838333382100707348886585343 rfl
  have hInt84 : (-51079071931470246235542776901131 : Int) * 1099511627776 ≤ (-495328885949 : Int) * 113383319886491953130331176960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83086481553109852422982290374656 rfl
  have hBridge85 : (rup ((q11EdgeS003G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P08AtanValue.hi))) = N3.frac (-495328885949) 1099511627776 := root129_rup_cert (-495328885949 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G028082P08.g.lo = N3.frac (-495328885967) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-495328885967 : Int) * 1099511627776 = (-495328885967 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P08AtanValue.lo))) = q11EdgeS003G028082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G028082P08.g.hi = N3.frac (-495328885949) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-495328885949 : Int) * 1099511627776 = (-495328885949 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P08AtanValue.hi))) = q11EdgeS003G028082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G028082P08.l.lo = N3.frac (303758914159) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (303758914159 : Int) * 2199023255552 = (303758914159 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P08LogValue.lo) = q11EdgeS003G028082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G028082P08.l.hi = N3.frac (75939728547) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (75939728547 : Int) * 549755813888 = (75939728547 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P08LogValue.hi) = q11EdgeS003G028082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G028082P08.a.lo = N3.frac (335912491485) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (335912491485 : Int) * 274877906944 = (335912491485 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G028082P08AtanValue.lo = q11EdgeS003G028082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G028082P08.a.hi = N3.frac (671824982971) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (671824982971 : Int) * 549755813888 = (671824982971 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G028082P08AtanValue.hi = q11EdgeS003G028082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G028082P08_exact : edge (q11EdgeS003G028082X - pinnedEdge 8) q11EdgeS003G028082Y = q11EdgeS003G028082P08 := by
  rw [q11EdgeS003G028082P08U_exact]
  exact q11EdgeS003G028082P08AtU_exact

end Li2Lean.P0.Q11Data
end
