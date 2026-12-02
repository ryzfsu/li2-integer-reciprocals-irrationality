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
def q11EdgeS003G028082P03U : Rat := ((87860095473480941079 : Rat) / 51560764353094761250)
def q11EdgeS003G028082P03LogArgument : Rat := ((8128636593812398025521136575055469684241 : Rat) / 2658512420675367433571100422194501562500)
def q11EdgeS003G028082P03AtanArgument : Rat := ((87860095473480941079 : Rat) / 20229686532500000000)
theorem q11EdgeS003G028082P03U_exact : q11EdgeS003G028082X - pinnedEdge 3 = q11EdgeS003G028082P03U := by
  have hBridge1 : q11EdgeS003G028082X = N3.frac (480342292776660667441) (206243057412379045000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51560764353094761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((480342292776660667441 : Int) * 32 - (20 : Int) * 206243057412379045000) * (51560764353094761250 : Int) = (87860095473480941079 : Int) * 206243057412379045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G028082X - pinnedEdge 3) = N3.frac (87860095473480941079) (51560764353094761250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G028082P03U = N3.frac (87860095473480941079) (51560764353094761250) := rfl
  have hInt9 : (51560764353094761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (51560764353094761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (87860095473480941079 : Int) * 51560764353094761250 = (87860095473480941079 : Int) * 51560764353094761250 := rfl
  have hBridge12 : (q11EdgeS003G028082X - pinnedEdge 3) = q11EdgeS003G028082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G028082P03LogArgument_exact : q11EdgeS003G028082P03U ^ 2 + q11EdgeS003G028082Y ^ 2 = q11EdgeS003G028082P03LogArgument := by
  have hBridge1 : q11EdgeS003G028082P03U = N3.frac (87860095473480941079) (51560764353094761250) := rfl
  have hInt2 : (51560764353094761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (51560764353094761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2658512420675367433571100422194501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87860095473480941079 : Int) * (87860095473480941079 : Int) * (2658512420675367433571100422194501562500 : Int) = (7719396376609186151964886575055469684241 : Int) * 51560764353094761250 * 51560764353094761250 := rfl
  have hBridge6 : (q11EdgeS003G028082P03U * q11EdgeS003G028082P03U) = N3.frac (7719396376609186151964886575055469684241) (2658512420675367433571100422194501562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P03U ^ 2) = (q11EdgeS003G028082P03U * q11EdgeS003G028082P03U) := pow_two q11EdgeS003G028082P03U
  have hBridge8 : (q11EdgeS003G028082P03U ^ 2) = N3.frac (7719396376609186151964886575055469684241) (2658512420675367433571100422194501562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
  have hInt10 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1701447949232235157485504270204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16183749226000000 : Int) * (16183749226000000 : Int) * (1701447949232235157485504270204481 : Int) = (261913739010055599076000000000000 : Int) * 41248611482475809 * 41248611482475809 := rfl
  have hBridge14 : (q11EdgeS003G028082Y * q11EdgeS003G028082Y) = N3.frac (261913739010055599076000000000000) (1701447949232235157485504270204481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G028082Y ^ 2) = (q11EdgeS003G028082Y * q11EdgeS003G028082Y) := pow_two q11EdgeS003G028082Y
  have hBridge16 : (q11EdgeS003G028082Y ^ 2) = N3.frac (261913739010055599076000000000000) (1701447949232235157485504270204481) := hBridge15.trans hBridge14
  have hInt17 : (2658512420675367433571100422194501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1701447949232235157485504270204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2658512420675367433571100422194501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7719396376609186151964886575055469684241 : Int) * 1701447949232235157485504270204481 + (261913739010055599076000000000000 : Int) * 2658512420675367433571100422194501562500) * (2658512420675367433571100422194501562500 : Int) = (8128636593812398025521136575055469684241 : Int) * 2658512420675367433571100422194501562500 * 1701447949232235157485504270204481 := rfl
  have hBridge21 : ((q11EdgeS003G028082P03U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = N3.frac (8128636593812398025521136575055469684241) (2658512420675367433571100422194501562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G028082P03LogArgument = N3.frac (8128636593812398025521136575055469684241) (2658512420675367433571100422194501562500) := rfl
  have hInt23 : (2658512420675367433571100422194501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2658512420675367433571100422194501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8128636593812398025521136575055469684241 : Int) * 2658512420675367433571100422194501562500 = (8128636593812398025521136575055469684241 : Int) * 2658512420675367433571100422194501562500 := rfl
  have hBridge26 : ((q11EdgeS003G028082P03U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = q11EdgeS003G028082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G028082P03AtanArgument_exact : q11EdgeS003G028082P03U / q11EdgeS003G028082Y = q11EdgeS003G028082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G028082P03U = N3.frac (87860095473480941079) (51560764353094761250) := rfl
  have hBridge2 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
  have hInt3 : (51560764353094761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20229686532500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16183749226000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (87860095473480941079 : Int) * 41248611482475809 * (20229686532500000000 : Int) = (87860095473480941079 : Int) * 51560764353094761250 * (16183749226000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G028082P03U / q11EdgeS003G028082Y) = N3.frac (87860095473480941079) (20229686532500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G028082P03AtanArgument = N3.frac (87860095473480941079) (20229686532500000000) := rfl
  have hInt10 : (20229686532500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (20229686532500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87860095473480941079 : Int) * 20229686532500000000 = (87860095473480941079 : Int) * 20229686532500000000 := rfl
  have hBridge13 : (q11EdgeS003G028082P03U / q11EdgeS003G028082Y) = q11EdgeS003G028082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G028082P03LogK : Int := 2
def q11EdgeS003G028082P03LogDown : Rat := ((420231742353 : Rat) / 549755813888)
def q11EdgeS003G028082P03LogUp : Rat := ((840463484707 : Rat) / 1099511627776)
def q11EdgeS003G028082P03LogY : Rat := ((-129524071535 : Rat) / 969987556241)
theorem q11EdgeS003G028082P03LogK_exact : logRed q11EdgeS003G028082P03LogArgument = q11EdgeS003G028082P03LogK := by
  have hBridge1 : q11EdgeS003G028082P03LogArgument = N3.frac (8128636593812398025521136575055469684241) (2658512420675367433571100422194501562500) := rfl
  have hInt2 : (2658512420675367433571100422194501562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1043803246626812542805841943431884283139 : Int) * 8128636593812398025521136575055469684241 + (3191520641876650266656153446560038237741 : Int) * 2658512420675367433571100422194501562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G028082P03LogArgument.num = (8128636593812398025521136575055469684241 : Int) ∧ q11EdgeS003G028082P03LogArgument.den = (2658512420675367433571100422194501562500 : Nat) := N3.canonical hInt2 (-1043803246626812542805841943431884283139) (3191520641876650266656153446560038237741) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 8128636593812398025521136575055469684241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (8128636593812398025521136575055469684241 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 8128636593812398025521136575055469684241 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2658512420675367433571100422194501562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2658512420675367433571100422194501562500 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2658512420675367433571100422194501562500 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (2658512420675367433571100422194501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10634049682701469734284401688778006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8128636593812398025521136575055469684241 : Int) * 1 * (10634049682701469734284401688778006250000 : Int) = (8128636593812398025521136575055469684241 : Int) * 2658512420675367433571100422194501562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G028082P03LogArgument / pow2z (2 : Int)) = N3.frac (8128636593812398025521136575055469684241) (10634049682701469734284401688778006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10634049682701469734284401688778006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10634049682701469734284401688778006249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (8128636593812398025521136575055469684241 : Int) * 3 ≤ (4 : Int) * 10634049682701469734284401688778006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18150288949368684860574197029945615947277 rfl
  have hBridge42 : (q11EdgeS003G028082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (10634049682701469734284401688778006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10634049682701469734284401688778006249999 rfl
  have hInt45 : (2 : Int) * 10634049682701469734284401688778006250000 ≤ (8128636593812398025521136575055469684241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3117810416034254607994606347610396552723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G028082P03LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G028082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G028082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8128636593812398025521136575055469684241 : Int) - (Nat.log2 2658512420675367433571100422194501562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G028082P03LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G028082P03LogDown_exact : rdn (q11EdgeS003G028082P03LogArgument / pow2z q11EdgeS003G028082P03LogK) = q11EdgeS003G028082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G028082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G028082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G028082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P03LogArgument = N3.frac (8128636593812398025521136575055469684241) (2658512420675367433571100422194501562500) := rfl
  have hInt10 : (2658512420675367433571100422194501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10634049682701469734284401688778006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8128636593812398025521136575055469684241 : Int) * 1 * (10634049682701469734284401688778006250000 : Int) = (8128636593812398025521136575055469684241 : Int) * 2658512420675367433571100422194501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P03LogArgument / pow2z q11EdgeS003G028082P03LogK) = N3.frac (8128636593812398025521136575055469684241) (10634049682701469734284401688778006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10634049682701469734284401688778006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (840463484706 : Int) * 10634049682701469734284401688778006250000 ≤ (8128636593812398025521136575055469684241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2219021826293143722214642285995232578016 rfl
  have hInt18 : (8128636593812398025521136575055469684241 : Int) * 1099511627776 < ((840463484706 : Int)+1) * 10634049682701469734284401688778006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8415027856408326012069759402782773671983 rfl
  have hBridge19 : (rdn (q11EdgeS003G028082P03LogArgument / pow2z q11EdgeS003G028082P03LogK)) = N3.frac (840463484706) 1099511627776 := root129_rdn_cert (840463484706 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G028082P03LogDown = N3.frac (420231742353) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (840463484706 : Int) * 549755813888 = (420231742353 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G028082P03LogArgument / pow2z q11EdgeS003G028082P03LogK)) = q11EdgeS003G028082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G028082P03LogUp_exact : rup (q11EdgeS003G028082P03LogArgument / pow2z q11EdgeS003G028082P03LogK) = q11EdgeS003G028082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G028082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G028082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G028082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P03LogArgument = N3.frac (8128636593812398025521136575055469684241) (2658512420675367433571100422194501562500) := rfl
  have hInt10 : (2658512420675367433571100422194501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10634049682701469734284401688778006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8128636593812398025521136575055469684241 : Int) * 1 * (10634049682701469734284401688778006250000 : Int) = (8128636593812398025521136575055469684241 : Int) * 2658512420675367433571100422194501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P03LogArgument / pow2z q11EdgeS003G028082P03LogK) = N3.frac (8128636593812398025521136575055469684241) (10634049682701469734284401688778006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10634049682701469734284401688778006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((840463484707 : Int)-1) * 10634049682701469734284401688778006250000 < (8128636593812398025521136575055469684241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2219021826293143722214642285995232578015 rfl
  have hInt18 : (8128636593812398025521136575055469684241 : Int) * 1099511627776 ≤ (840463484707 : Int) * 10634049682701469734284401688778006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8415027856408326012069759402782773671984 rfl
  have hBridge19 : (rup (q11EdgeS003G028082P03LogArgument / pow2z q11EdgeS003G028082P03LogK)) = N3.frac (840463484707) 1099511627776 := root129_rup_cert (840463484707 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G028082P03LogUp = N3.frac (840463484707) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (840463484707 : Int) * 1099511627776 = (840463484707 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G028082P03LogArgument / pow2z q11EdgeS003G028082P03LogK)) = q11EdgeS003G028082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G028082P03LogY_exact : logCoordinate q11EdgeS003G028082P03LogDown = q11EdgeS003G028082P03LogY := by
  have hBridge1 : q11EdgeS003G028082P03LogDown = N3.frac (420231742353) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((420231742353 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-129524071535 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G028082P03LogDown - (1 : Rat)) = N3.frac (-129524071535) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((420231742353 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (969987556241 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G028082P03LogDown + (1 : Rat)) = N3.frac (969987556241) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-129524071535 : Int) * 549755813888 * (969987556241 : Int) = (-129524071535 : Int) * 549755813888 * (969987556241 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G028082P03LogDown - (1 : Rat)) / (q11EdgeS003G028082P03LogDown + (1 : Rat))) = N3.frac (-129524071535) (969987556241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G028082P03LogDown = ((q11EdgeS003G028082P03LogDown - (1 : Rat)) / (q11EdgeS003G028082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G028082P03LogDown = N3.frac (-129524071535) (969987556241) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G028082P03LogY = N3.frac (-129524071535) (969987556241) := rfl
  have hInt23 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-129524071535 : Int) * 969987556241 = (-129524071535 : Int) * 969987556241 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G028082P03LogDown = q11EdgeS003G028082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G028082P03LogH0 : Rat := ((514039257854802703272428553026239988602462779572974675328431444933551927329140368074183677880506429326008913270547068655868 : Rat) / 510969365007378384106289635023934451282765357279232774509080431463040951687214028755251241262387817835450220078721324839893)
def q11EdgeS003G028082P03LogH1 : Rat := ((182987844464673318438718248596869480685726616762576095832423856070844826809766129837558242633815111 : Rat) / 543078409311043439738604755997401050054861589909319861674596106464071945131751375542743920929977653)
def q11EdgeS003G028082P03LogH2 : Rat := ((584660021198323144396719728459826579135648236824319182606105646584294427488 : Rat) / 2886025844774024685592661300985584207051249105952205745204255363484531193065)
def q11EdgeS003G028082P03LogH3 : Rat := ((88872635667956187902123671516838961437722328664239 : Rat) / 613476436102115582910853240688266293311572825846773)
def q11EdgeS003G028082P03LogH4 : Rat := ((10500622817849292693856916 : Rat) / 93146710066976326666958019)
def q11EdgeS003G028082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082P03LogP1 : Rat := ((16776485107003797256225 : Rat) / 940875859262387138050081)
def q11EdgeS003G028082P03LogP2 : Rat := ((281450452545520210674012365501304838301250625 : Rat) / 885247382542735328875690102003270264518864106561)
def q11EdgeS003G028082P03LogP3 : Rat := ((4721749325489398793423028425482326413728601094829803917361066390625 : Rat) / 832907891709675233937275988740428342583333075310881888947837045738681441)
def q11EdgeS003G028082P03LogP4 : Rat := ((79214357238078124036264310101681741455377611319958112975306073332199285616799439062890625 : Rat) / 783662928298763982306788969693219408448573722812871373267815449443105259930377165285344763246721)
def q11EdgeS003G028082P03LogP5 : Rat := ((1328938484465496098408018592300026417957245942746222167388356139435525912964516098674787551316979944592275390625 : Rat) / 737329531035178043443419386758924172125202535756468650085253147854315947600597444091271632413258034394589062162657034401)
def q11EdgeS003G028082P03LogP6 : Rat := ((22294916692759592470241508993957891137755820933601423475643966944172464292904771067638469108018117827949784187105723094688965087890625 : Rat) / 693735556072256086290895277797387235783242887170070608447217720995696259992015474458950398966165691106698312337484497291912510013213961277836481)
theorem q11EdgeS003G028082P03LogH6_exact : hsum (q11EdgeS003G028082P03LogY ^ 2) 6 0 = q11EdgeS003G028082P03LogH6 := by
  have hBridge1 : q11EdgeS003G028082P03LogY = N3.frac (-129524071535) (969987556241) := rfl
  have hInt2 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-129524071535 : Int) * (-129524071535 : Int) * (940875859262387138050081 : Int) = (16776485107003797256225 : Int) * 969987556241 * 969987556241 := rfl
  have hBridge6 : (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogY) = N3.frac (16776485107003797256225) (940875859262387138050081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P03LogY ^ 2) = (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogY) := pow_two q11EdgeS003G028082P03LogY
  have hBridge8 : (q11EdgeS003G028082P03LogY ^ 2) = N3.frac (16776485107003797256225) (940875859262387138050081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G028082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G028082P03LogH5_exact : hsum (q11EdgeS003G028082P03LogY ^ 2) 5 1 = q11EdgeS003G028082P03LogH5 := by
  have hBridge1 : q11EdgeS003G028082P03LogY = N3.frac (-129524071535) (969987556241) := rfl
  have hInt2 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-129524071535 : Int) * (-129524071535 : Int) * (940875859262387138050081 : Int) = (16776485107003797256225 : Int) * 969987556241 * 969987556241 := rfl
  have hBridge6 : (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogY) = N3.frac (16776485107003797256225) (940875859262387138050081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P03LogY ^ 2) = (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogY) := pow_two q11EdgeS003G028082P03LogY
  have hBridge8 : (q11EdgeS003G028082P03LogY ^ 2) = N3.frac (16776485107003797256225) (940875859262387138050081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16776485107003797256225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 940875859262387138050081 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G028082P03LogY ^ 2) * q11EdgeS003G028082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082P03LogY ^ 2) * q11EdgeS003G028082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082P03LogY ^ 2) * q11EdgeS003G028082P03LogH6)) = q11EdgeS003G028082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P03LogY ^ 2) 5 0 q11EdgeS003G028082P03LogH6 q11EdgeS003G028082P03LogH5 q11EdgeS003G028082P03LogH6_exact hBridge32
theorem q11EdgeS003G028082P03LogH4_exact : hsum (q11EdgeS003G028082P03LogY ^ 2) 4 2 = q11EdgeS003G028082P03LogH4 := by
  have hBridge1 : q11EdgeS003G028082P03LogY = N3.frac (-129524071535) (969987556241) := rfl
  have hInt2 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-129524071535 : Int) * (-129524071535 : Int) * (940875859262387138050081 : Int) = (16776485107003797256225 : Int) * 969987556241 * 969987556241 := rfl
  have hBridge6 : (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogY) = N3.frac (16776485107003797256225) (940875859262387138050081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P03LogY ^ 2) = (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogY) := pow_two q11EdgeS003G028082P03LogY
  have hBridge8 : (q11EdgeS003G028082P03LogY ^ 2) = N3.frac (16776485107003797256225) (940875859262387138050081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P03LogH4 = N3.frac (10500622817849292693856916) (93146710066976326666958019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10349634451886258518550891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16776485107003797256225 : Int) * (1 : Int) * (10349634451886258518550891 : Int) = (16776485107003797256225 : Int) * 940875859262387138050081 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G028082P03LogY ^ 2) * q11EdgeS003G028082P03LogH5) = N3.frac (16776485107003797256225) (10349634451886258518550891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10349634451886258518550891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (93146710066976326666958019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10349634451886258518550891 + (16776485107003797256225 : Int) * 9) * (93146710066976326666958019 : Int) = (10500622817849292693856916 : Int) * 9 * 10349634451886258518550891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082P03LogY ^ 2) * q11EdgeS003G028082P03LogH5)) = N3.frac (10500622817849292693856916) (93146710066976326666958019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93146710066976326666958019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93146710066976326666958019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10500622817849292693856916 : Int) * 93146710066976326666958019 = (10500622817849292693856916 : Int) * 93146710066976326666958019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082P03LogY ^ 2) * q11EdgeS003G028082P03LogH5)) = q11EdgeS003G028082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P03LogY ^ 2) 4 1 q11EdgeS003G028082P03LogH5 q11EdgeS003G028082P03LogH4 q11EdgeS003G028082P03LogH5_exact hBridge32
theorem q11EdgeS003G028082P03LogH3_exact : hsum (q11EdgeS003G028082P03LogY ^ 2) 3 3 = q11EdgeS003G028082P03LogH3 := by
  have hBridge1 : q11EdgeS003G028082P03LogY = N3.frac (-129524071535) (969987556241) := rfl
  have hInt2 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-129524071535 : Int) * (-129524071535 : Int) * (940875859262387138050081 : Int) = (16776485107003797256225 : Int) * 969987556241 * 969987556241 := rfl
  have hBridge6 : (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogY) = N3.frac (16776485107003797256225) (940875859262387138050081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P03LogY ^ 2) = (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogY) := pow_two q11EdgeS003G028082P03LogY
  have hBridge8 : (q11EdgeS003G028082P03LogY ^ 2) = N3.frac (16776485107003797256225) (940875859262387138050081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P03LogH3 = N3.frac (88872635667956187902123671516838961437722328664239) (613476436102115582910853240688266293311572825846773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P03LogH4 = N3.frac (10500622817849292693856916) (93146710066976326666958019) := rfl
  have hInt19 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93146710066976326666958019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (87639490871730797558693320098323756187367546549539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16776485107003797256225 : Int) * (10500622817849292693856916 : Int) * (87639490871730797558693320098323756187367546549539 : Int) = (176163542317912906204335916930743607193540302100 : Int) * 940875859262387138050081 * 93146710066976326666958019 := rfl
  have hBridge23 : ((q11EdgeS003G028082P03LogY ^ 2) * q11EdgeS003G028082P03LogH4) = N3.frac (176163542317912906204335916930743607193540302100) (87639490871730797558693320098323756187367546549539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (87639490871730797558693320098323756187367546549539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (613476436102115582910853240688266293311572825846773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 87639490871730797558693320098323756187367546549539 + (176163542317912906204335916930743607193540302100 : Int) * 7) * (613476436102115582910853240688266293311572825846773 : Int) = (88872635667956187902123671516838961437722328664239 : Int) * 7 * 87639490871730797558693320098323756187367546549539 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082P03LogY ^ 2) * q11EdgeS003G028082P03LogH4)) = N3.frac (88872635667956187902123671516838961437722328664239) (613476436102115582910853240688266293311572825846773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (613476436102115582910853240688266293311572825846773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (613476436102115582910853240688266293311572825846773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88872635667956187902123671516838961437722328664239 : Int) * 613476436102115582910853240688266293311572825846773 = (88872635667956187902123671516838961437722328664239 : Int) * 613476436102115582910853240688266293311572825846773 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082P03LogY ^ 2) * q11EdgeS003G028082P03LogH4)) = q11EdgeS003G028082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P03LogY ^ 2) 3 2 q11EdgeS003G028082P03LogH4 q11EdgeS003G028082P03LogH3 q11EdgeS003G028082P03LogH4_exact hBridge32
theorem q11EdgeS003G028082P03LogH2_exact : hsum (q11EdgeS003G028082P03LogY ^ 2) 2 4 = q11EdgeS003G028082P03LogH2 := by
  have hBridge1 : q11EdgeS003G028082P03LogY = N3.frac (-129524071535) (969987556241) := rfl
  have hInt2 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-129524071535 : Int) * (-129524071535 : Int) * (940875859262387138050081 : Int) = (16776485107003797256225 : Int) * 969987556241 * 969987556241 := rfl
  have hBridge6 : (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogY) = N3.frac (16776485107003797256225) (940875859262387138050081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P03LogY ^ 2) = (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogY) := pow_two q11EdgeS003G028082P03LogY
  have hBridge8 : (q11EdgeS003G028082P03LogY ^ 2) = N3.frac (16776485107003797256225) (940875859262387138050081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P03LogH2 = N3.frac (584660021198323144396719728459826579135648236824319182606105646584294427488) (2886025844774024685592661300985584207051249105952205745204255363484531193065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P03LogH3 = N3.frac (88872635667956187902123671516838961437722328664239) (613476436102115582910853240688266293311572825846773) := rfl
  have hInt19 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (613476436102115582910853240688266293311572825846773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (577205168954804937118532260197116841410249821190441149040851072696906238613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16776485107003797256225 : Int) * (88872635667956187902123671516838961437722328664239 : Int) * (577205168954804937118532260197116841410249821190441149040851072696906238613 : Int) = (1490970448703641455637493652541947545079683126775606713050914777477637775 : Int) * 940875859262387138050081 * 613476436102115582910853240688266293311572825846773 := rfl
  have hBridge23 : ((q11EdgeS003G028082P03LogY ^ 2) * q11EdgeS003G028082P03LogH3) = N3.frac (1490970448703641455637493652541947545079683126775606713050914777477637775) (577205168954804937118532260197116841410249821190441149040851072696906238613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (577205168954804937118532260197116841410249821190441149040851072696906238613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2886025844774024685592661300985584207051249105952205745204255363484531193065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 577205168954804937118532260197116841410249821190441149040851072696906238613 + (1490970448703641455637493652541947545079683126775606713050914777477637775 : Int) * 5) * (2886025844774024685592661300985584207051249105952205745204255363484531193065 : Int) = (584660021198323144396719728459826579135648236824319182606105646584294427488 : Int) * 5 * 577205168954804937118532260197116841410249821190441149040851072696906238613 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082P03LogY ^ 2) * q11EdgeS003G028082P03LogH3)) = N3.frac (584660021198323144396719728459826579135648236824319182606105646584294427488) (2886025844774024685592661300985584207051249105952205745204255363484531193065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2886025844774024685592661300985584207051249105952205745204255363484531193065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2886025844774024685592661300985584207051249105952205745204255363484531193065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (584660021198323144396719728459826579135648236824319182606105646584294427488 : Int) * 2886025844774024685592661300985584207051249105952205745204255363484531193065 = (584660021198323144396719728459826579135648236824319182606105646584294427488 : Int) * 2886025844774024685592661300985584207051249105952205745204255363484531193065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082P03LogY ^ 2) * q11EdgeS003G028082P03LogH3)) = q11EdgeS003G028082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P03LogY ^ 2) 2 3 q11EdgeS003G028082P03LogH3 q11EdgeS003G028082P03LogH2 q11EdgeS003G028082P03LogH3_exact hBridge32
theorem q11EdgeS003G028082P03LogH1_exact : hsum (q11EdgeS003G028082P03LogY ^ 2) 1 5 = q11EdgeS003G028082P03LogH1 := by
  have hBridge1 : q11EdgeS003G028082P03LogY = N3.frac (-129524071535) (969987556241) := rfl
  have hInt2 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-129524071535 : Int) * (-129524071535 : Int) * (940875859262387138050081 : Int) = (16776485107003797256225 : Int) * 969987556241 * 969987556241 := rfl
  have hBridge6 : (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogY) = N3.frac (16776485107003797256225) (940875859262387138050081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P03LogY ^ 2) = (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogY) := pow_two q11EdgeS003G028082P03LogY
  have hBridge8 : (q11EdgeS003G028082P03LogY ^ 2) = N3.frac (16776485107003797256225) (940875859262387138050081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P03LogH1 = N3.frac (182987844464673318438718248596869480685726616762576095832423856070844826809766129837558242633815111) (543078409311043439738604755997401050054861589909319861674596106464071945131751375542743920929977653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P03LogH2 = N3.frac (584660021198323144396719728459826579135648236824319182606105646584294427488) (2886025844774024685592661300985584207051249105952205745204255363484531193065) := rfl
  have hInt19 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2886025844774024685592661300985584207051249105952205745204255363484531193065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (543078409311043439738604755997401050054861589909319861674596106464071945131751375542743920929977653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16776485107003797256225 : Int) * (584660021198323144396719728459826579135648236824319182606105646584294427488 : Int) * (543078409311043439738604755997401050054861589909319861674596106464071945131751375542743920929977653 : Int) = (1961708027658838525849996597735797334106086792802808607558487249487511765849004656643602323822560 : Int) * 940875859262387138050081 * 2886025844774024685592661300985584207051249105952205745204255363484531193065 := rfl
  have hBridge23 : ((q11EdgeS003G028082P03LogY ^ 2) * q11EdgeS003G028082P03LogH2) = N3.frac (1961708027658838525849996597735797334106086792802808607558487249487511765849004656643602323822560) (543078409311043439738604755997401050054861589909319861674596106464071945131751375542743920929977653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (543078409311043439738604755997401050054861589909319861674596106464071945131751375542743920929977653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (543078409311043439738604755997401050054861589909319861674596106464071945131751375542743920929977653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 543078409311043439738604755997401050054861589909319861674596106464071945131751375542743920929977653 + (1961708027658838525849996597735797334106086792802808607558487249487511765849004656643602323822560 : Int) * 3) * (543078409311043439738604755997401050054861589909319861674596106464071945131751375542743920929977653 : Int) = (182987844464673318438718248596869480685726616762576095832423856070844826809766129837558242633815111 : Int) * 3 * 543078409311043439738604755997401050054861589909319861674596106464071945131751375542743920929977653 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082P03LogY ^ 2) * q11EdgeS003G028082P03LogH2)) = N3.frac (182987844464673318438718248596869480685726616762576095832423856070844826809766129837558242633815111) (543078409311043439738604755997401050054861589909319861674596106464071945131751375542743920929977653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (543078409311043439738604755997401050054861589909319861674596106464071945131751375542743920929977653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (543078409311043439738604755997401050054861589909319861674596106464071945131751375542743920929977653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182987844464673318438718248596869480685726616762576095832423856070844826809766129837558242633815111 : Int) * 543078409311043439738604755997401050054861589909319861674596106464071945131751375542743920929977653 = (182987844464673318438718248596869480685726616762576095832423856070844826809766129837558242633815111 : Int) * 543078409311043439738604755997401050054861589909319861674596106464071945131751375542743920929977653 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082P03LogY ^ 2) * q11EdgeS003G028082P03LogH2)) = q11EdgeS003G028082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P03LogY ^ 2) 1 4 q11EdgeS003G028082P03LogH2 q11EdgeS003G028082P03LogH1 q11EdgeS003G028082P03LogH2_exact hBridge32
theorem q11EdgeS003G028082P03LogH0_exact : hsum (q11EdgeS003G028082P03LogY ^ 2) 0 6 = q11EdgeS003G028082P03LogH0 := by
  have hBridge1 : q11EdgeS003G028082P03LogY = N3.frac (-129524071535) (969987556241) := rfl
  have hInt2 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-129524071535 : Int) * (-129524071535 : Int) * (940875859262387138050081 : Int) = (16776485107003797256225 : Int) * 969987556241 * 969987556241 := rfl
  have hBridge6 : (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogY) = N3.frac (16776485107003797256225) (940875859262387138050081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P03LogY ^ 2) = (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogY) := pow_two q11EdgeS003G028082P03LogY
  have hBridge8 : (q11EdgeS003G028082P03LogY ^ 2) = N3.frac (16776485107003797256225) (940875859262387138050081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P03LogH0 = N3.frac (514039257854802703272428553026239988602462779572974675328431444933551927329140368074183677880506429326008913270547068655868) (510969365007378384106289635023934451282765357279232774509080431463040951687214028755251241262387817835450220078721324839893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P03LogH1 = N3.frac (182987844464673318438718248596869480685726616762576095832423856070844826809766129837558242633815111) (543078409311043439738604755997401050054861589909319861674596106464071945131751375542743920929977653) := rfl
  have hInt19 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (543078409311043439738604755997401050054861589909319861674596106464071945131751375542743920929977653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (510969365007378384106289635023934451282765357279232774509080431463040951687214028755251241262387817835450220078721324839893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16776485107003797256225 : Int) * (182987844464673318438718248596869480685726616762576095832423856070844826809766129837558242633815111 : Int) * (510969365007378384106289635023934451282765357279232774509080431463040951687214028755251241262387817835450220078721324839893 : Int) = (3069892847424319166138918002305537319697422293741900819351013470510975641926339318932436618118611490558693191825743815975 : Int) * 940875859262387138050081 * 543078409311043439738604755997401050054861589909319861674596106464071945131751375542743920929977653 := rfl
  have hBridge23 : ((q11EdgeS003G028082P03LogY ^ 2) * q11EdgeS003G028082P03LogH1) = N3.frac (3069892847424319166138918002305537319697422293741900819351013470510975641926339318932436618118611490558693191825743815975) (510969365007378384106289635023934451282765357279232774509080431463040951687214028755251241262387817835450220078721324839893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (510969365007378384106289635023934451282765357279232774509080431463040951687214028755251241262387817835450220078721324839893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (510969365007378384106289635023934451282765357279232774509080431463040951687214028755251241262387817835450220078721324839893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 510969365007378384106289635023934451282765357279232774509080431463040951687214028755251241262387817835450220078721324839893 + (3069892847424319166138918002305537319697422293741900819351013470510975641926339318932436618118611490558693191825743815975 : Int) * 1) * (510969365007378384106289635023934451282765357279232774509080431463040951687214028755251241262387817835450220078721324839893 : Int) = (514039257854802703272428553026239988602462779572974675328431444933551927329140368074183677880506429326008913270547068655868 : Int) * 1 * 510969365007378384106289635023934451282765357279232774509080431463040951687214028755251241262387817835450220078721324839893 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082P03LogY ^ 2) * q11EdgeS003G028082P03LogH1)) = N3.frac (514039257854802703272428553026239988602462779572974675328431444933551927329140368074183677880506429326008913270547068655868) (510969365007378384106289635023934451282765357279232774509080431463040951687214028755251241262387817835450220078721324839893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (510969365007378384106289635023934451282765357279232774509080431463040951687214028755251241262387817835450220078721324839893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (510969365007378384106289635023934451282765357279232774509080431463040951687214028755251241262387817835450220078721324839893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (514039257854802703272428553026239988602462779572974675328431444933551927329140368074183677880506429326008913270547068655868 : Int) * 510969365007378384106289635023934451282765357279232774509080431463040951687214028755251241262387817835450220078721324839893 = (514039257854802703272428553026239988602462779572974675328431444933551927329140368074183677880506429326008913270547068655868 : Int) * 510969365007378384106289635023934451282765357279232774509080431463040951687214028755251241262387817835450220078721324839893 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082P03LogY ^ 2) * q11EdgeS003G028082P03LogH1)) = q11EdgeS003G028082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P03LogY ^ 2) 0 5 q11EdgeS003G028082P03LogH1 q11EdgeS003G028082P03LogH0 q11EdgeS003G028082P03LogH1_exact hBridge32
theorem q11EdgeS003G028082P03LogP0_exact : (q11EdgeS003G028082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G028082P03LogP0 := by
  have hBridge1 : q11EdgeS003G028082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G028082P03LogP1_exact : (q11EdgeS003G028082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G028082P03LogP1 := by
  have hBridge1 : q11EdgeS003G028082P03LogP1 = N3.frac (16776485107003797256225) (940875859262387138050081) := rfl
  have hBridge2 : q11EdgeS003G028082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082P03LogY = N3.frac (-129524071535) (969987556241) := rfl
  have hInt4 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-129524071535 : Int) * (-129524071535 : Int) * (940875859262387138050081 : Int) = (16776485107003797256225 : Int) * 969987556241 * 969987556241 := rfl
  have hBridge8 : (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogY) = N3.frac (16776485107003797256225) (940875859262387138050081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P03LogY ^ 2) = (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogY) := pow_two q11EdgeS003G028082P03LogY
  have hBridge10 : (q11EdgeS003G028082P03LogY ^ 2) = N3.frac (16776485107003797256225) (940875859262387138050081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (16776485107003797256225 : Int) * (940875859262387138050081 : Int) = (16776485107003797256225 : Int) * 1 * 940875859262387138050081 := rfl
  have hBridge15 : (q11EdgeS003G028082P03LogP0 * (q11EdgeS003G028082P03LogY ^ 2)) = N3.frac (16776485107003797256225) (940875859262387138050081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16776485107003797256225 : Int) * 940875859262387138050081 = (16776485107003797256225 : Int) * 940875859262387138050081 := rfl
  have hBridge19 : (q11EdgeS003G028082P03LogP0 * (q11EdgeS003G028082P03LogY ^ 2)) = q11EdgeS003G028082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P03LogY ^ 2) 0 q11EdgeS003G028082P03LogP0 q11EdgeS003G028082P03LogP1 q11EdgeS003G028082P03LogP0_exact hBridge19
theorem q11EdgeS003G028082P03LogP2_exact : (q11EdgeS003G028082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G028082P03LogP2 := by
  have hBridge1 : q11EdgeS003G028082P03LogP2 = N3.frac (281450452545520210674012365501304838301250625) (885247382542735328875690102003270264518864106561) := rfl
  have hBridge2 : q11EdgeS003G028082P03LogP1 = N3.frac (16776485107003797256225) (940875859262387138050081) := rfl
  have hBridge3 : q11EdgeS003G028082P03LogY = N3.frac (-129524071535) (969987556241) := rfl
  have hInt4 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-129524071535 : Int) * (-129524071535 : Int) * (940875859262387138050081 : Int) = (16776485107003797256225 : Int) * 969987556241 * 969987556241 := rfl
  have hBridge8 : (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogY) = N3.frac (16776485107003797256225) (940875859262387138050081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P03LogY ^ 2) = (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogY) := pow_two q11EdgeS003G028082P03LogY
  have hBridge10 : (q11EdgeS003G028082P03LogY ^ 2) = N3.frac (16776485107003797256225) (940875859262387138050081) := hBridge9.trans hBridge8
  have hInt11 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (885247382542735328875690102003270264518864106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16776485107003797256225 : Int) * (16776485107003797256225 : Int) * (885247382542735328875690102003270264518864106561 : Int) = (281450452545520210674012365501304838301250625 : Int) * 940875859262387138050081 * 940875859262387138050081 := rfl
  have hBridge15 : (q11EdgeS003G028082P03LogP1 * (q11EdgeS003G028082P03LogY ^ 2)) = N3.frac (281450452545520210674012365501304838301250625) (885247382542735328875690102003270264518864106561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (885247382542735328875690102003270264518864106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (885247382542735328875690102003270264518864106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (281450452545520210674012365501304838301250625 : Int) * 885247382542735328875690102003270264518864106561 = (281450452545520210674012365501304838301250625 : Int) * 885247382542735328875690102003270264518864106561 := rfl
  have hBridge19 : (q11EdgeS003G028082P03LogP1 * (q11EdgeS003G028082P03LogY ^ 2)) = q11EdgeS003G028082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P03LogY ^ 2) 1 q11EdgeS003G028082P03LogP1 q11EdgeS003G028082P03LogP2 q11EdgeS003G028082P03LogP1_exact hBridge19
theorem q11EdgeS003G028082P03LogP3_exact : (q11EdgeS003G028082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G028082P03LogP3 := by
  have hBridge1 : q11EdgeS003G028082P03LogP3 = N3.frac (4721749325489398793423028425482326413728601094829803917361066390625) (832907891709675233937275988740428342583333075310881888947837045738681441) := rfl
  have hBridge2 : q11EdgeS003G028082P03LogP2 = N3.frac (281450452545520210674012365501304838301250625) (885247382542735328875690102003270264518864106561) := rfl
  have hBridge3 : q11EdgeS003G028082P03LogY = N3.frac (-129524071535) (969987556241) := rfl
  have hInt4 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-129524071535 : Int) * (-129524071535 : Int) * (940875859262387138050081 : Int) = (16776485107003797256225 : Int) * 969987556241 * 969987556241 := rfl
  have hBridge8 : (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogY) = N3.frac (16776485107003797256225) (940875859262387138050081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P03LogY ^ 2) = (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogY) := pow_two q11EdgeS003G028082P03LogY
  have hBridge10 : (q11EdgeS003G028082P03LogY ^ 2) = N3.frac (16776485107003797256225) (940875859262387138050081) := hBridge9.trans hBridge8
  have hInt11 : (885247382542735328875690102003270264518864106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (832907891709675233937275988740428342583333075310881888947837045738681441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (281450452545520210674012365501304838301250625 : Int) * (16776485107003797256225 : Int) * (832907891709675233937275988740428342583333075310881888947837045738681441 : Int) = (4721749325489398793423028425482326413728601094829803917361066390625 : Int) * 885247382542735328875690102003270264518864106561 * 940875859262387138050081 := rfl
  have hBridge15 : (q11EdgeS003G028082P03LogP2 * (q11EdgeS003G028082P03LogY ^ 2)) = N3.frac (4721749325489398793423028425482326413728601094829803917361066390625) (832907891709675233937275988740428342583333075310881888947837045738681441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (832907891709675233937275988740428342583333075310881888947837045738681441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (832907891709675233937275988740428342583333075310881888947837045738681441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4721749325489398793423028425482326413728601094829803917361066390625 : Int) * 832907891709675233937275988740428342583333075310881888947837045738681441 = (4721749325489398793423028425482326413728601094829803917361066390625 : Int) * 832907891709675233937275988740428342583333075310881888947837045738681441 := rfl
  have hBridge19 : (q11EdgeS003G028082P03LogP2 * (q11EdgeS003G028082P03LogY ^ 2)) = q11EdgeS003G028082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P03LogY ^ 2) 2 q11EdgeS003G028082P03LogP2 q11EdgeS003G028082P03LogP3 q11EdgeS003G028082P03LogP2_exact hBridge19
theorem q11EdgeS003G028082P03LogP4_exact : (q11EdgeS003G028082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G028082P03LogP4 := by
  have hBridge1 : q11EdgeS003G028082P03LogP4 = N3.frac (79214357238078124036264310101681741455377611319958112975306073332199285616799439062890625) (783662928298763982306788969693219408448573722812871373267815449443105259930377165285344763246721) := rfl
  have hBridge2 : q11EdgeS003G028082P03LogP3 = N3.frac (4721749325489398793423028425482326413728601094829803917361066390625) (832907891709675233937275988740428342583333075310881888947837045738681441) := rfl
  have hBridge3 : q11EdgeS003G028082P03LogY = N3.frac (-129524071535) (969987556241) := rfl
  have hInt4 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-129524071535 : Int) * (-129524071535 : Int) * (940875859262387138050081 : Int) = (16776485107003797256225 : Int) * 969987556241 * 969987556241 := rfl
  have hBridge8 : (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogY) = N3.frac (16776485107003797256225) (940875859262387138050081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P03LogY ^ 2) = (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogY) := pow_two q11EdgeS003G028082P03LogY
  have hBridge10 : (q11EdgeS003G028082P03LogY ^ 2) = N3.frac (16776485107003797256225) (940875859262387138050081) := hBridge9.trans hBridge8
  have hInt11 : (832907891709675233937275988740428342583333075310881888947837045738681441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (783662928298763982306788969693219408448573722812871373267815449443105259930377165285344763246721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4721749325489398793423028425482326413728601094829803917361066390625 : Int) * (16776485107003797256225 : Int) * (783662928298763982306788969693219408448573722812871373267815449443105259930377165285344763246721 : Int) = (79214357238078124036264310101681741455377611319958112975306073332199285616799439062890625 : Int) * 832907891709675233937275988740428342583333075310881888947837045738681441 * 940875859262387138050081 := rfl
  have hBridge15 : (q11EdgeS003G028082P03LogP3 * (q11EdgeS003G028082P03LogY ^ 2)) = N3.frac (79214357238078124036264310101681741455377611319958112975306073332199285616799439062890625) (783662928298763982306788969693219408448573722812871373267815449443105259930377165285344763246721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (783662928298763982306788969693219408448573722812871373267815449443105259930377165285344763246721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (783662928298763982306788969693219408448573722812871373267815449443105259930377165285344763246721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79214357238078124036264310101681741455377611319958112975306073332199285616799439062890625 : Int) * 783662928298763982306788969693219408448573722812871373267815449443105259930377165285344763246721 = (79214357238078124036264310101681741455377611319958112975306073332199285616799439062890625 : Int) * 783662928298763982306788969693219408448573722812871373267815449443105259930377165285344763246721 := rfl
  have hBridge19 : (q11EdgeS003G028082P03LogP3 * (q11EdgeS003G028082P03LogY ^ 2)) = q11EdgeS003G028082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P03LogY ^ 2) 3 q11EdgeS003G028082P03LogP3 q11EdgeS003G028082P03LogP4 q11EdgeS003G028082P03LogP3_exact hBridge19
theorem q11EdgeS003G028082P03LogP5_exact : (q11EdgeS003G028082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G028082P03LogP5 := by
  have hBridge1 : q11EdgeS003G028082P03LogP5 = N3.frac (1328938484465496098408018592300026417957245942746222167388356139435525912964516098674787551316979944592275390625) (737329531035178043443419386758924172125202535756468650085253147854315947600597444091271632413258034394589062162657034401) := rfl
  have hBridge2 : q11EdgeS003G028082P03LogP4 = N3.frac (79214357238078124036264310101681741455377611319958112975306073332199285616799439062890625) (783662928298763982306788969693219408448573722812871373267815449443105259930377165285344763246721) := rfl
  have hBridge3 : q11EdgeS003G028082P03LogY = N3.frac (-129524071535) (969987556241) := rfl
  have hInt4 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-129524071535 : Int) * (-129524071535 : Int) * (940875859262387138050081 : Int) = (16776485107003797256225 : Int) * 969987556241 * 969987556241 := rfl
  have hBridge8 : (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogY) = N3.frac (16776485107003797256225) (940875859262387138050081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P03LogY ^ 2) = (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogY) := pow_two q11EdgeS003G028082P03LogY
  have hBridge10 : (q11EdgeS003G028082P03LogY ^ 2) = N3.frac (16776485107003797256225) (940875859262387138050081) := hBridge9.trans hBridge8
  have hInt11 : (783662928298763982306788969693219408448573722812871373267815449443105259930377165285344763246721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (737329531035178043443419386758924172125202535756468650085253147854315947600597444091271632413258034394589062162657034401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79214357238078124036264310101681741455377611319958112975306073332199285616799439062890625 : Int) * (16776485107003797256225 : Int) * (737329531035178043443419386758924172125202535756468650085253147854315947600597444091271632413258034394589062162657034401 : Int) = (1328938484465496098408018592300026417957245942746222167388356139435525912964516098674787551316979944592275390625 : Int) * 783662928298763982306788969693219408448573722812871373267815449443105259930377165285344763246721 * 940875859262387138050081 := rfl
  have hBridge15 : (q11EdgeS003G028082P03LogP4 * (q11EdgeS003G028082P03LogY ^ 2)) = N3.frac (1328938484465496098408018592300026417957245942746222167388356139435525912964516098674787551316979944592275390625) (737329531035178043443419386758924172125202535756468650085253147854315947600597444091271632413258034394589062162657034401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (737329531035178043443419386758924172125202535756468650085253147854315947600597444091271632413258034394589062162657034401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (737329531035178043443419386758924172125202535756468650085253147854315947600597444091271632413258034394589062162657034401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1328938484465496098408018592300026417957245942746222167388356139435525912964516098674787551316979944592275390625 : Int) * 737329531035178043443419386758924172125202535756468650085253147854315947600597444091271632413258034394589062162657034401 = (1328938484465496098408018592300026417957245942746222167388356139435525912964516098674787551316979944592275390625 : Int) * 737329531035178043443419386758924172125202535756468650085253147854315947600597444091271632413258034394589062162657034401 := rfl
  have hBridge19 : (q11EdgeS003G028082P03LogP4 * (q11EdgeS003G028082P03LogY ^ 2)) = q11EdgeS003G028082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P03LogY ^ 2) 4 q11EdgeS003G028082P03LogP4 q11EdgeS003G028082P03LogP5 q11EdgeS003G028082P03LogP4_exact hBridge19
theorem q11EdgeS003G028082P03LogP6_exact : (q11EdgeS003G028082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G028082P03LogP6 := by
  have hBridge1 : q11EdgeS003G028082P03LogP6 = N3.frac (22294916692759592470241508993957891137755820933601423475643966944172464292904771067638469108018117827949784187105723094688965087890625) (693735556072256086290895277797387235783242887170070608447217720995696259992015474458950398966165691106698312337484497291912510013213961277836481) := rfl
  have hBridge2 : q11EdgeS003G028082P03LogP5 = N3.frac (1328938484465496098408018592300026417957245942746222167388356139435525912964516098674787551316979944592275390625) (737329531035178043443419386758924172125202535756468650085253147854315947600597444091271632413258034394589062162657034401) := rfl
  have hBridge3 : q11EdgeS003G028082P03LogY = N3.frac (-129524071535) (969987556241) := rfl
  have hInt4 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-129524071535 : Int) * (-129524071535 : Int) * (940875859262387138050081 : Int) = (16776485107003797256225 : Int) * 969987556241 * 969987556241 := rfl
  have hBridge8 : (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogY) = N3.frac (16776485107003797256225) (940875859262387138050081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P03LogY ^ 2) = (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogY) := pow_two q11EdgeS003G028082P03LogY
  have hBridge10 : (q11EdgeS003G028082P03LogY ^ 2) = N3.frac (16776485107003797256225) (940875859262387138050081) := hBridge9.trans hBridge8
  have hInt11 : (737329531035178043443419386758924172125202535756468650085253147854315947600597444091271632413258034394589062162657034401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (693735556072256086290895277797387235783242887170070608447217720995696259992015474458950398966165691106698312337484497291912510013213961277836481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1328938484465496098408018592300026417957245942746222167388356139435525912964516098674787551316979944592275390625 : Int) * (16776485107003797256225 : Int) * (693735556072256086290895277797387235783242887170070608447217720995696259992015474458950398966165691106698312337484497291912510013213961277836481 : Int) = (22294916692759592470241508993957891137755820933601423475643966944172464292904771067638469108018117827949784187105723094688965087890625 : Int) * 737329531035178043443419386758924172125202535756468650085253147854315947600597444091271632413258034394589062162657034401 * 940875859262387138050081 := rfl
  have hBridge15 : (q11EdgeS003G028082P03LogP5 * (q11EdgeS003G028082P03LogY ^ 2)) = N3.frac (22294916692759592470241508993957891137755820933601423475643966944172464292904771067638469108018117827949784187105723094688965087890625) (693735556072256086290895277797387235783242887170070608447217720995696259992015474458950398966165691106698312337484497291912510013213961277836481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (693735556072256086290895277797387235783242887170070608447217720995696259992015474458950398966165691106698312337484497291912510013213961277836481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (693735556072256086290895277797387235783242887170070608447217720995696259992015474458950398966165691106698312337484497291912510013213961277836481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22294916692759592470241508993957891137755820933601423475643966944172464292904771067638469108018117827949784187105723094688965087890625 : Int) * 693735556072256086290895277797387235783242887170070608447217720995696259992015474458950398966165691106698312337484497291912510013213961277836481 = (22294916692759592470241508993957891137755820933601423475643966944172464292904771067638469108018117827949784187105723094688965087890625 : Int) * 693735556072256086290895277797387235783242887170070608447217720995696259992015474458950398966165691106698312337484497291912510013213961277836481 := rfl
  have hBridge19 : (q11EdgeS003G028082P03LogP5 * (q11EdgeS003G028082P03LogY ^ 2)) = q11EdgeS003G028082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P03LogY ^ 2) 5 q11EdgeS003G028082P03LogP5 q11EdgeS003G028082P03LogP6 q11EdgeS003G028082P03LogP5_exact hBridge19
def q11EdgeS003G028082P03LogPositive : QI := ⟨((1228843313389 : Rat) / 1099511627776), ((1228843313411 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G028082P03LogPositive_exact : logPos q11EdgeS003G028082P03LogArgument q11EdgeS003G028082P03LogK = q11EdgeS003G028082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G028082P03LogArgument q11EdgeS003G028082P03LogK q11EdgeS003G028082P03LogDown q11EdgeS003G028082P03LogUp q11EdgeS003G028082P03LogY q11EdgeS003G028082P03LogH0 q11EdgeS003G028082P03LogP6 q11EdgeS003G028082P03LogPositive
    q11EdgeS003G028082P03LogDown_exact q11EdgeS003G028082P03LogUp_exact q11EdgeS003G028082P03LogY_exact q11EdgeS003G028082P03LogH0_exact q11EdgeS003G028082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P03LogDown = N3.frac (420231742353) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G028082P03LogUp = N3.frac (840463484707) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G028082P03LogY = N3.frac (-129524071535) (969987556241) := rfl
  have hBridge7 : q11EdgeS003G028082P03LogH0 = N3.frac (514039257854802703272428553026239988602462779572974675328431444933551927329140368074183677880506429326008913270547068655868) (510969365007378384106289635023934451282765357279232774509080431463040951687214028755251241262387817835450220078721324839893) := rfl
  have hBridge8 : q11EdgeS003G028082P03LogP6 = N3.frac (22294916692759592470241508993957891137755820933601423475643966944172464292904771067638469108018117827949784187105723094688965087890625) (693735556072256086290895277797387235783242887170070608447217720995696259992015474458950398966165691106698312337484497291912510013213961277836481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (420231742353 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 420231742352 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G028082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (969987556241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 969987556240 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-129524071535 : Int) * 1 < (0 : Int) * 969987556241 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129524071534 rfl
  have hBridge16 : q11EdgeS003G028082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G028082P03LogY) = N3.frac (129524071535) (969987556241) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-129524071535) (969987556241))
  have hInt18 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (510969365007378384106289635023934451282765357279232774509080431463040951687214028755251241262387817835450220078721324839893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (495633925677522497733267317874613981944738836587896259605457126178948981037587681557838454608085463290617033232164528525501741657922213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-129524071535 : Int) * (514039257854802703272428553026239988602462779572974675328431444933551927329140368074183677880506429326008913270547068655868 : Int) * (495633925677522497733267317874613981944738836587896259605457126178948981037587681557838454608085463290617033232164528525501741657922213 : Int) = (-66580457606183775981969414495347249015822973738584908599983154092916793157016698524496796880524111934049400318501949329167203129517380 : Int) * 969987556241 * 510969365007378384106289635023934451282765357279232774509080431463040951687214028755251241262387817835450220078721324839893 := rfl
  have hBridge22 : (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogH0) = N3.frac (-66580457606183775981969414495347249015822973738584908599983154092916793157016698524496796880524111934049400318501949329167203129517380) (495633925677522497733267317874613981944738836587896259605457126178948981037587681557838454608085463290617033232164528525501741657922213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (495633925677522497733267317874613981944738836587896259605457126178948981037587681557838454608085463290617033232164528525501741657922213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (495633925677522497733267317874613981944738836587896259605457126178948981037587681557838454608085463290617033232164528525501741657922213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-66580457606183775981969414495347249015822973738584908599983154092916793157016698524496796880524111934049400318501949329167203129517380 : Int) * (495633925677522497733267317874613981944738836587896259605457126178948981037587681557838454608085463290617033232164528525501741657922213 : Int) = (-133160915212367551963938828990694498031645947477169817199966308185833586314033397048993593761048223868098800637003898658334406259034760 : Int) * 1 * 495633925677522497733267317874613981944738836587896259605457126178948981037587681557838454608085463290617033232164528525501741657922213 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogH0)) = N3.frac (-133160915212367551963938828990694498031645947477169817199966308185833586314033397048993593761048223868098800637003898658334406259034760) (495633925677522497733267317874613981944738836587896259605457126178948981037587681557838454608085463290617033232164528525501741657922213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (693735556072256086290895277797387235783242887170070608447217720995696259992015474458950398966165691106698312337484497291912510013213961277836481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (672914856712018909560844332358734469972153837704242081643136688824284772507958468242693449163023031558483162770275527989404598000893852918151809840789027921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129524071535 : Int) * (22294916692759592470241508993957891137755820933601423475643966944172464292904771067638469108018117827949784187105723094688965087890625 : Int) * (672914856712018909560844332358734469972153837704242081643136688824284772507958468242693449163023031558483162770275527989404598000893852918151809840789027921 : Int) = (2887728384579859071673008569659747774504427489966441259437137504668169616451430760707603396264826335623426669438493502724395092619062874755859375 : Int) * 969987556241 * 693735556072256086290895277797387235783242887170070608447217720995696259992015474458950398966165691106698312337484497291912510013213961277836481 := rfl
  have hBridge32 : ((-q11EdgeS003G028082P03LogY) * q11EdgeS003G028082P03LogP6) = N3.frac (2887728384579859071673008569659747774504427489966441259437137504668169616451430760707603396264826335623426669438493502724395092619062874755859375) (672914856712018909560844332358734469972153837704242081643136688824284772507958468242693449163023031558483162770275527989404598000893852918151809840789027921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (969987556241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-129524071535 : Int) * (-129524071535 : Int) * (940875859262387138050081 : Int) = (16776485107003797256225 : Int) * 969987556241 * 969987556241 := rfl
  have hBridge37 : (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogY) = N3.frac (16776485107003797256225) (940875859262387138050081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G028082P03LogY ^ 2) = (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogY) := pow_two q11EdgeS003G028082P03LogY
  have hBridge39 : (q11EdgeS003G028082P03LogY ^ 2) = N3.frac (16776485107003797256225) (940875859262387138050081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 940875859262387138050081 - (16776485107003797256225 : Int) * 1) * (940875859262387138050081 : Int) = (924099374155383340793856 : Int) * 1 * 940875859262387138050081 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G028082P03LogY ^ 2)) = N3.frac (924099374155383340793856) (940875859262387138050081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (672914856712018909560844332358734469972153837704242081643136688824284772507958468242693449163023031558483162770275527989404598000893852918151809840789027921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (940875859262387138050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (660916306679328024832288487371114857332641187746473308204629921407113634794529508976684880938452728360146168826089749359252666532996506386378735269441437696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (924099374155383340793856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2887728384579859071673008569659747774504427489966441259437137504668169616451430760707603396264826335623426669438493502724395092619062874755859375 : Int) * 940875859262387138050081 * (660916306679328024832288487371114857332641187746473308204629921407113634794529508976684880938452728360146168826089749359252666532996506386378735269441437696 : Int) = (2887728384579859071673008569659747774504427489966441259437137504668169616451430760707603396264826335623426669438493502724395092619062874755859375 : Int) * 672914856712018909560844332358734469972153837704242081643136688824284772507958468242693449163023031558483162770275527989404598000893852918151809840789027921 * (924099374155383340793856 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G028082P03LogY) * q11EdgeS003G028082P03LogP6) / ((1 : Rat) - (q11EdgeS003G028082P03LogY ^ 2))) = N3.frac (2887728384579859071673008569659747774504427489966441259437137504668169616451430760707603396264826335623426669438493502724395092619062874755859375) (660916306679328024832288487371114857332641187746473308204629921407113634794529508976684880938452728360146168826089749359252666532996506386378735269441437696) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (660916306679328024832288487371114857332641187746473308204629921407113634794529508976684880938452728360146168826089749359252666532996506386378735269441437696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (330458153339664012416144243685557428666320593873236654102314960703556817397264754488342440469226364180073084413044874679626333266498253193189367634720718848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2887728384579859071673008569659747774504427489966441259437137504668169616451430760707603396264826335623426669438493502724395092619062874755859375 : Int) * (330458153339664012416144243685557428666320593873236654102314960703556817397264754488342440469226364180073084413044874679626333266498253193189367634720718848 : Int) = (2887728384579859071673008569659747774504427489966441259437137504668169616451430760707603396264826335623426669438493502724395092619062874755859375 : Int) * 1 * 660916306679328024832288487371114857332641187746473308204629921407113634794529508976684880938452728360146168826089749359252666532996506386378735269441437696 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G028082P03LogY) * q11EdgeS003G028082P03LogP6) / ((1 : Rat) - (q11EdgeS003G028082P03LogY ^ 2)))) = N3.frac (2887728384579859071673008569659747774504427489966441259437137504668169616451430760707603396264826335623426669438493502724395092619062874755859375) (330458153339664012416144243685557428666320593873236654102314960703556817397264754488342440469226364180073084413044874679626333266498253193189367634720718848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G028082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G028082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G028082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G028082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((840463484707 : Int) * 549755813888 - (420231742353 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G028082P03LogUp - q11EdgeS003G028082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (840463484706 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (420231742353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (840463484706 : Int) = (1 : Int) * 1099511627776 * (420231742353 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G028082P03LogUp - q11EdgeS003G028082P03LogDown) / q11EdgeS003G028082P03LogDown) = N3.frac (1) (840463484706) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (495633925677522497733267317874613981944738836587896259605457126178948981037587681557838454608085463290617033232164528525501741657922213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (330458153339664012416144243685557428666320593873236654102314960703556817397264754488342440469226364180073084413044874679626333266498253193189367634720718848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (25445277807154128956043106763787922007306685728239222365878251974173874939589386095602367916130430041865627499804455350331227661520365495875581307873495351296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-133160915212367551963938828990694498031645947477169817199966308185833586314033397048993593761048223868098800637003898658334406259034760 : Int) * 330458153339664012416144243685557428666320593873236654102314960703556817397264754488342440469226364180073084413044874679626333266498253193189367634720718848 - (2887728384579859071673008569659747774504427489966441259437137504668169616451430760707603396264826335623426669438493502724395092619062874755859375 : Int) * 495633925677522497733267317874613981944738836587896259605457126178948981037587681557838454608085463290617033232164528525501741657922213) * (25445277807154128956043106763787922007306685728239222365878251974173874939589386095602367916130430041865627499804455350331227661520365495875581307873495351296 : Int) = (-6836328800761628402093394342030125414999123651098332684064129501408672256606884977405334220048209569581427935246876847198513974803033389631483652471239973795 : Int) * 495633925677522497733267317874613981944738836587896259605457126178948981037587681557838454608085463290617033232164528525501741657922213 * 330458153339664012416144243685557428666320593873236654102314960703556817397264754488342440469226364180073084413044874679626333266498253193189367634720718848 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082P03LogY) * q11EdgeS003G028082P03LogP6) / ((1 : Rat) - (q11EdgeS003G028082P03LogY ^ 2))))) = N3.frac (-6836328800761628402093394342030125414999123651098332684064129501408672256606884977405334220048209569581427935246876847198513974803033389631483652471239973795) (25445277807154128956043106763787922007306685728239222365878251974173874939589386095602367916130430041865627499804455350331227661520365495875581307873495351296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G028082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (25445277807154128956043106763787922007306685728239222365878251974173874939589386095602367916130430041865627499804455350331227661520365495875581307873495351296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (12133253959252418973943284398931466106084196914786921675624013888441979856295292899895843465867247601445020437147357630887616949806387660920897153794048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6836328800761628402093394342030125414999123651098332684064129501408672256606884977405334220048209569581427935246876847198513974803033389631483652471239973795 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 25445277807154128956043106763787922007306685728239222365878251974173874939589386095602367916130430041865627499804455350331227661520365495875581307873495351296) * (12133253959252418973943284398931466106084196914786921675624013888441979856295292899895843465867247601445020437147357630887616949806387660920897153794048000000000000000000000 : Int) = (13560445947849863114470833049053323897136879254794028168850958987027056408286564195062223045916867024146323039930526169046035185104083602511605635082805753105542791418790657 : Int) * 25445277807154128956043106763787922007306685728239222365878251974173874939589386095602367916130430041865627499804455350331227661520365495875581307873495351296 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082P03LogY) * q11EdgeS003G028082P03LogP6) / ((1 : Rat) - (q11EdgeS003G028082P03LogY ^ 2))))) + ((q11EdgeS003G028082P03LogK : Rat) * L2.lo)) = N3.frac (13560445947849863114470833049053323897136879254794028168850958987027056408286564195062223045916867024146323039930526169046035185104083602511605635082805753105542791418790657) (12133253959252418973943284398931466106084196914786921675624013888441979856295292899895843465867247601445020437147357630887616949806387660920897153794048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (495633925677522497733267317874613981944738836587896259605457126178948981037587681557838454608085463290617033232164528525501741657922213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (330458153339664012416144243685557428666320593873236654102314960703556817397264754488342440469226364180073084413044874679626333266498253193189367634720718848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (8481759269051376318681035587929307335768895242746407455292750658057958313196462031867455972043476680621875833268151783443742553840121831958527102624498450432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-133160915212367551963938828990694498031645947477169817199966308185833586314033397048993593761048223868098800637003898658334406259034760 : Int) * 330458153339664012416144243685557428666320593873236654102314960703556817397264754488342440469226364180073084413044874679626333266498253193189367634720718848 + (2887728384579859071673008569659747774504427489966441259437137504668169616451430760707603396264826335623426669438493502724395092619062874755859375 : Int) * 495633925677522497733267317874613981944738836587896259605457126178948981037587681557838454608085463290617033232164528525501741657922213) * (8481759269051376318681035587929307335768895242746407455292750658057958313196462031867455972043476680621875833268151783443742553840121831958527102624498450432 : Int) = (-2278776266772306076956032014997494031757174164608216950203099182485117693629328952157271294299746215518881559853623046701661991794492181789382656586279210015 : Int) * 495633925677522497733267317874613981944738836587896259605457126178948981037587681557838454608085463290617033232164528525501741657922213 * 330458153339664012416144243685557428666320593873236654102314960703556817397264754488342440469226364180073084413044874679626333266498253193189367634720718848 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082P03LogY) * q11EdgeS003G028082P03LogP6) / ((1 : Rat) - (q11EdgeS003G028082P03LogY ^ 2))))) = N3.frac (-2278776266772306076956032014997494031757174164608216950203099182485117693629328952157271294299746215518881559853623046701661991794492181789382656586279210015) (8481759269051376318681035587929307335768895242746407455292750658057958313196462031867455972043476680621875833268151783443742553840121831958527102624498450432) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8481759269051376318681035587929307335768895242746407455292750658057958313196462031867455972043476680621875833268151783443742553840121831958527102624498450432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (840463484706 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (25445277807154128956043106763787922007306685728239222365878251974173874939589386095602367916130430041865627499804455350331227661520365495875581307873495351296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2278776266772306076956032014997494031757174164608216950203099182485117693629328952157271294299746215518881559853623046701661991794492181789382656586279210015 : Int) * 840463484706 + (1 : Int) * 8481759269051376318681035587929307335768895242746407455292750658057958313196462031867455972043476680621875833268151783443742553840121831958527102624498450432) * (25445277807154128956043106763787922007306685728239222365878251974173874939589386095602367916130430041865627499804455350331227661520365495875581307873495351296 : Int) = (-6836328800286642938401279280262617316441341469382667024370632976227674300869231566627064183499795041294523327567891949685178802756869767307179909682081064029 : Int) * 8481759269051376318681035587929307335768895242746407455292750658057958313196462031867455972043476680621875833268151783443742553840121831958527102624498450432 * 840463484706 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082P03LogY) * q11EdgeS003G028082P03LogP6) / ((1 : Rat) - (q11EdgeS003G028082P03LogY ^ 2))))) + ((q11EdgeS003G028082P03LogUp - q11EdgeS003G028082P03LogDown) / q11EdgeS003G028082P03LogDown)) = N3.frac (-6836328800286642938401279280262617316441341469382667024370632976227674300869231566627064183499795041294523327567891949685178802756869767307179909682081064029) (25445277807154128956043106763787922007306685728239222365878251974173874939589386095602367916130430041865627499804455350331227661520365495875581307873495351296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G028082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (25445277807154128956043106763787922007306685728239222365878251974173874939589386095602367916130430041865627499804455350331227661520365495875581307873495351296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (12133253959252418973943284398931466106084196914786921675624013888441979856295292899895843465867247601445020437147357630887616949806387660920897153794048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6836328800286642938401279280262617316441341469382667024370632976227674300869231566627064183499795041294523327567891949685178802756869767307179909682081064029 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 25445277807154128956043106763787922007306685728239222365878251974173874939589386095602367916130430041865627499804455350331227661520365495875581307873495351296) * (12133253959252418973943284398931466106084196914786921675624013888441979856295292899895843465867247601445020437147357630887616949806387660920897153794048000000000000000000000 : Int) = (13560445948076353833189841312346502625464567660423778183970564002132054234132954878582834707078095824194249629663290297538899043825708231067364205807388253924630374300597503 : Int) * 25445277807154128956043106763787922007306685728239222365878251974173874939589386095602367916130430041865627499804455350331227661520365495875581307873495351296 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082P03LogY) * q11EdgeS003G028082P03LogP6) / ((1 : Rat) - (q11EdgeS003G028082P03LogY ^ 2))))) + ((q11EdgeS003G028082P03LogUp - q11EdgeS003G028082P03LogDown) / q11EdgeS003G028082P03LogDown)) + ((q11EdgeS003G028082P03LogK : Rat) * L2.hi)) = N3.frac (13560445948076353833189841312346502625464567660423778183970564002132054234132954878582834707078095824194249629663290297538899043825708231067364205807388253924630374300597503) (12133253959252418973943284398931466106084196914786921675624013888441979856295292899895843465867247601445020437147357630887616949806387660920897153794048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (12133253959252418973943284398931466106084196914786921675624013888441979856295292899895843465867247601445020437147357630887616949806387660920897153794048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1228843313389 : Int) * 12133253959252418973943284398931466106084196914786921675624013888441979856295292899895843465867247601445020437147357630887616949806387660920897153794048000000000000000000000 ≤ (13560445947849863114470833049053323897136879254794028168850958987027056408286564195062223045916867024146323039930526169046035185104083602511605635082805753105542791418790657 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10920874896889410891263313032275786341455642739877394515938520935830455670929465236041183119898924140165303693879029762441314499284984262492549319384249720897359791450488832 rfl
  have hInt115 : (13560445947849863114470833049053323897136879254794028168850958987027056408286564195062223045916867024146323039930526169046035185104083602511605635082805753105542791418790657 : Int) * 1099511627776 < ((1228843313389 : Int)+1) * 12133253959252418973943284398931466106084196914786921675624013888441979856295292899895843465867247601445020437147357630887616949806387660920897153794048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1212379062363008082679971366655679764628554174909527159685492952611524185365827663854660345968323461279716743268327868446302450521403398428347834409798279102640208549511167 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082P03LogY) * q11EdgeS003G028082P03LogP6) / ((1 : Rat) - (q11EdgeS003G028082P03LogY ^ 2))))) + ((q11EdgeS003G028082P03LogK : Rat) * L2.lo))) = N3.frac (1228843313389) 1099511627776 := root129_rdn_cert (1228843313389 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (12133253959252418973943284398931466106084196914786921675624013888441979856295292899895843465867247601445020437147357630887616949806387660920897153794048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1228843313411 : Int)-1) * 12133253959252418973943284398931466106084196914786921675624013888441979856295292899895843465867247601445020437147357630887616949806387660920897153794048000000000000000000000 < (13560445948076353833189841312346502625464567660423778183970564002132054234132954878582834707078095824194249629663290297538899043825708231067364205807388253924630374300597503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5151720567481541564332074555589359318976109025469560816103456327854864060917300348778506657753716000643890272835282416775348347944321459002634343309083266382118052931043327 rfl
  have hInt119 : (13560445948076353833189841312346502625464567660423778183970564002132054234132954878582834707078095824194249629663290297538899043825708231067364205807388253924630374300597503 : Int) * 1099511627776 ≤ (1228843313411 : Int) * 12133253959252418973943284398931466106084196914786921675624013888441979856295292899895843465867247601445020437147357630887616949806387660920897153794048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6981533391770877409611209843342106787108087889317360859520557560587115795377992551117336808113531600801130164312075214112268601862066201918262810484964733617881947068956672 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082P03LogY) * q11EdgeS003G028082P03LogP6) / ((1 : Rat) - (q11EdgeS003G028082P03LogY ^ 2))))) + ((q11EdgeS003G028082P03LogUp - q11EdgeS003G028082P03LogDown) / q11EdgeS003G028082P03LogDown)) + ((q11EdgeS003G028082P03LogK : Rat) * L2.hi))) = N3.frac (1228843313411) 1099511627776 := root129_rup_cert (1228843313411 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G028082P03LogPositive.lo = N3.frac (1228843313389) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G028082P03LogPositive.hi = N3.frac (1228843313411) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1228843313389 : Int) * 1099511627776 = (1228843313389 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082P03LogY) * q11EdgeS003G028082P03LogP6) / ((1 : Rat) - (q11EdgeS003G028082P03LogY ^ 2))))) + ((q11EdgeS003G028082P03LogK : Rat) * L2.lo))) = q11EdgeS003G028082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1228843313411 : Int) * 1099511627776 = (1228843313411 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G028082P03LogY * q11EdgeS003G028082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082P03LogY) * q11EdgeS003G028082P03LogP6) / ((1 : Rat) - (q11EdgeS003G028082P03LogY ^ 2))))) + ((q11EdgeS003G028082P03LogUp - q11EdgeS003G028082P03LogDown) / q11EdgeS003G028082P03LogDown)) + ((q11EdgeS003G028082P03LogK : Rat) * L2.hi))) = q11EdgeS003G028082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G028082P03LogValue : QI := ⟨((1228843313389 : Rat) / 1099511627776), ((1228843313411 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G028082P03LogValue_exact : logI q11EdgeS003G028082P03LogArgument = q11EdgeS003G028082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G028082P03LogArgument q11EdgeS003G028082P03LogK q11EdgeS003G028082P03LogPositive q11EdgeS003G028082P03LogValue q11EdgeS003G028082P03LogK_exact q11EdgeS003G028082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P03LogArgument = N3.frac (8128636593812398025521136575055469684241) (2658512420675367433571100422194501562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2658512420675367433571100422194501562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2658512420675367433571100422194501562499 rfl
  have hInt7 : (0 : Int) * 2658512420675367433571100422194501562500 < (8128636593812398025521136575055469684241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8128636593812398025521136575055469684240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G028082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082P03LogPositive.lo = N3.frac (1228843313389) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G028082P03LogPositive.hi = N3.frac (1228843313411) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G028082P03LogValue.lo = N3.frac (1228843313389) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G028082P03LogValue.hi = N3.frac (1228843313411) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1228843313389 : Int) * 1099511627776 = (1228843313389 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G028082P03LogPositive.lo = q11EdgeS003G028082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1228843313411 : Int) * 1099511627776 = (1228843313411 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G028082P03LogPositive.hi = q11EdgeS003G028082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G028082P03AtanMagnitude : Rat := ((87860095473480941079 : Rat) / 20229686532500000000)
def q11EdgeS003G028082P03AtanReduced : Rat := ((20229686532500000000 : Rat) / 87860095473480941079)
def q11EdgeS003G028082P03AtanRatio : Rat := ((-6941349343480941079 : Rat) / 371670068426423764316)
def q11EdgeS003G028082P03AtanDown : Rat := ((-20534594965 : Rat) / 1099511627776)
def q11EdgeS003G028082P03AtanUp : Rat := ((-5133648741 : Rat) / 274877906944)
def q11EdgeS003G028082P03AtanIndex : Nat := 1
theorem q11EdgeS003G028082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G028082P03AtanArgument = q11EdgeS003G028082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G028082P03AtanArgument = N3.frac (87860095473480941079) (20229686532500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (20229686532500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20229686532499999999 rfl
  have hInt5 : (0 : Int) * 20229686532500000000 ≤ (87860095473480941079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87860095473480941079 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G028082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G028082P03AtanMagnitude = N3.frac (87860095473480941079) (20229686532500000000) := rfl
  have hInt8 : (20229686532500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20229686532500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (87860095473480941079 : Int) * 20229686532500000000 = (87860095473480941079 : Int) * 20229686532500000000 := rfl
  have hBridge11 : q11EdgeS003G028082P03AtanArgument = q11EdgeS003G028082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G028082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G028082P03AtanMagnitude = q11EdgeS003G028082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G028082P03AtanMagnitude = N3.frac (87860095473480941079) (20229686532500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (20229686532500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20229686532499999999 rfl
  have hInt5 : (1 : Int) * 20229686532500000000 < (87860095473480941079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67630408940980941078 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G028082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (20229686532500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87860095473480941079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (87860095473480941079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 20229686532500000000 * (87860095473480941079 : Int) = (20229686532500000000 : Int) * 1 * (87860095473480941079 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G028082P03AtanMagnitude) = N3.frac (20229686532500000000) (87860095473480941079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G028082P03AtanReduced = N3.frac (20229686532500000000) (87860095473480941079) := rfl
  have hInt14 : (87860095473480941079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (87860095473480941079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (20229686532500000000 : Int) * 87860095473480941079 = (20229686532500000000 : Int) * 87860095473480941079 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G028082P03AtanMagnitude) = q11EdgeS003G028082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G028082P03AtanIndex_exact : atIdx q11EdgeS003G028082P03AtanReduced = q11EdgeS003G028082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G028082P03AtanReduced = N3.frac (20229686532500000000) (87860095473480941079) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (87860095473480941079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87860095473480941078 rfl
  have hInt12 : (1 : Int) * 87860095473480941079 ≤ (20229686532500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73977396786519058921 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G028082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (87860095473480941079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87860095473480941078 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (20229686532500000000 : Int) * 8 < (3 : Int) * 87860095473480941079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101742794160442823236 rfl
  have hBridge25 : q11EdgeS003G028082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G028082P03AtanIndex]
theorem q11EdgeS003G028082P03AtanRatio_exact : (q11EdgeS003G028082P03AtanReduced - (q11EdgeS003G028082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G028082P03AtanReduced * ((q11EdgeS003G028082P03AtanIndex : Rat) / 4)) = q11EdgeS003G028082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G028082P03AtanReduced = N3.frac (20229686532500000000) (87860095473480941079) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G028082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G028082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G028082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G028082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (87860095473480941079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (351440381893923764316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((20229686532500000000 : Int) * 4 - (1 : Int) * 87860095473480941079) * (351440381893923764316 : Int) = (-6941349343480941079 : Int) * 87860095473480941079 * 4 := rfl
  have hBridge16 : (q11EdgeS003G028082P03AtanReduced - ((q11EdgeS003G028082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-6941349343480941079) (351440381893923764316) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (87860095473480941079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (87860095473480941079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20229686532500000000 : Int) * (1 : Int) * (87860095473480941079 : Int) = (5057421633125000000 : Int) * 87860095473480941079 * 4 := rfl
  have hBridge22 : (q11EdgeS003G028082P03AtanReduced * ((q11EdgeS003G028082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (5057421633125000000) (87860095473480941079) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (87860095473480941079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (87860095473480941079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 87860095473480941079 + (5057421633125000000 : Int) * 1) * (87860095473480941079 : Int) = (92917517106605941079 : Int) * 1 * 87860095473480941079 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G028082P03AtanReduced * ((q11EdgeS003G028082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (92917517106605941079) (87860095473480941079) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (351440381893923764316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (87860095473480941079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (371670068426423764316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (92917517106605941079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-6941349343480941079 : Int) * 87860095473480941079 * (371670068426423764316 : Int) = (-6941349343480941079 : Int) * 351440381893923764316 * (92917517106605941079 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G028082P03AtanReduced - ((q11EdgeS003G028082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082P03AtanReduced * ((q11EdgeS003G028082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-6941349343480941079) (371670068426423764316) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G028082P03AtanRatio = N3.frac (-6941349343480941079) (371670068426423764316) := rfl
  have hInt35 : (371670068426423764316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (371670068426423764316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-6941349343480941079 : Int) * 371670068426423764316 = (-6941349343480941079 : Int) * 371670068426423764316 := rfl
  have hBridge38 : ((q11EdgeS003G028082P03AtanReduced - ((q11EdgeS003G028082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082P03AtanReduced * ((q11EdgeS003G028082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G028082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G028082P03AtanDown_exact : rdn q11EdgeS003G028082P03AtanRatio = q11EdgeS003G028082P03AtanDown := by
  have hBridge1 : q11EdgeS003G028082P03AtanRatio = N3.frac (-6941349343480941079) (371670068426423764316) := rfl
  have hInt2 : 0 < (371670068426423764316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-20534594965 : Int) * 371670068426423764316 ≤ (-6941349343480941079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137848443876044458636 rfl
  have hInt4 : (-6941349343480941079 : Int) * 1099511627776 < ((-20534594965 : Int)+1) * 371670068426423764316 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233821624550379305679 rfl
  have hBridge5 : (rdn q11EdgeS003G028082P03AtanRatio) = N3.frac (-20534594965) 1099511627776 := root129_rdn_cert (-20534594965 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082P03AtanDown = N3.frac (-20534594965) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-20534594965 : Int) * 1099511627776 = (-20534594965 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G028082P03AtanRatio) = q11EdgeS003G028082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G028082P03AtanUp_exact : rup q11EdgeS003G028082P03AtanRatio = q11EdgeS003G028082P03AtanUp := by
  have hBridge1 : q11EdgeS003G028082P03AtanRatio = N3.frac (-6941349343480941079) (371670068426423764316) := rfl
  have hInt2 : 0 < (371670068426423764316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-20534594964 : Int)-1) * 371670068426423764316 < (-6941349343480941079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137848443876044458635 rfl
  have hInt4 : (-6941349343480941079 : Int) * 1099511627776 ≤ (-20534594964 : Int) * 371670068426423764316 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233821624550379305680 rfl
  have hBridge5 : (rup q11EdgeS003G028082P03AtanRatio) = N3.frac (-20534594964) 1099511627776 := root129_rup_cert (-20534594964 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082P03AtanUp = N3.frac (-5133648741) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-20534594964 : Int) * 274877906944 = (-5133648741 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G028082P03AtanRatio) = q11EdgeS003G028082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G028082P03AtanH0 : Rat := ((1789291151785389777238594324473425220376818589509069288929380528505580691471834757212215606976334862707062037551150401477593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS003G028082P03AtanH1 : Rat := ((493309770458176223263045967530007600487627109864014970924169051423645669401050120368483136134370271 : Rat) / (693 * 2 ^ 320))
def q11EdgeS003G028082P03AtanH2 : Rat := ((1224120044580452529027616514237754157590740322755418740083606913393452610893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G028082P03AtanH3 : Rat := ((144649421218842975937529349846046963316436529542799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G028082P03AtanH4 : Rat := ((13294388989447531491606911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G028082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082P03AtanP1 : Rat := ((421669590376603351225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G028082P03AtanP2 : Rat := ((177805243448372461549173579653900709000625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G028082P03AtanP3 : Rat := ((74975064171687452576764832462913879091891336146788895619515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G028082P03AtanP4 : Rat := ((31614704597734998161555793834748483076246429432139390348857626205270056886250390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G028082P03AtanP5 : Rat := ((13330959537604235302929401200534046529864243219113752069336920337057684605804962031691879483840322265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G028082P03AtanP6 : Rat := ((5621260247548651519356397826011364732992438376720932039055671774185838436635870538554323618149406785447053441768359619140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G028082P03AtanH6_exact : hsum (-q11EdgeS003G028082P03AtanDown ^ 2) 6 0 = q11EdgeS003G028082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G028082P03AtanDown = N3.frac (-20534594965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20534594965 : Int) * (-20534594965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (421669590376603351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanDown) = N3.frac (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P03AtanDown ^ 2) = (q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanDown) := pow_two q11EdgeS003G028082P03AtanDown
  have hBridge8 : (q11EdgeS003G028082P03AtanDown ^ 2) = N3.frac (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P03AtanDown ^ 2)) = N3.frac (-421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G028082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G028082P03AtanH5_exact : hsum (-q11EdgeS003G028082P03AtanDown ^ 2) 5 1 = q11EdgeS003G028082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G028082P03AtanDown = N3.frac (-20534594965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20534594965 : Int) * (-20534594965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (421669590376603351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanDown) = N3.frac (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P03AtanDown ^ 2) = (q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanDown) := pow_two q11EdgeS003G028082P03AtanDown
  have hBridge8 : (q11EdgeS003G028082P03AtanDown ^ 2) = N3.frac (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P03AtanDown ^ 2)) = N3.frac (-421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-421669590376603351225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P03AtanDown ^ 2)) * q11EdgeS003G028082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082P03AtanDown ^ 2)) * q11EdgeS003G028082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082P03AtanDown ^ 2)) * q11EdgeS003G028082P03AtanH6)) = q11EdgeS003G028082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P03AtanDown ^ 2) 5 0 q11EdgeS003G028082P03AtanH6 q11EdgeS003G028082P03AtanH5 q11EdgeS003G028082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ee40d33debdab601 : q11EdgeS003G028082P03AtanH4 = N3.frac (13294388989447531491606911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G028082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P03AtanH4_exact : hsum (-q11EdgeS003G028082P03AtanDown ^ 2) 4 2 = q11EdgeS003G028082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G028082P03AtanDown = N3.frac (-20534594965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20534594965 : Int) * (-20534594965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (421669590376603351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanDown) = N3.frac (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P03AtanDown ^ 2) = (q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanDown) := pow_two q11EdgeS003G028082P03AtanDown
  have hBridge8 : (q11EdgeS003G028082P03AtanDown ^ 2) = N3.frac (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P03AtanDown ^ 2)) = N3.frac (-421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P03AtanH4 = N3.frac (13294388989447531491606911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ee40d33debdab601
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-421669590376603351225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-421669590376603351225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P03AtanDown ^ 2)) * q11EdgeS003G028082P03AtanH5) = N3.frac (-421669590376603351225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-421669590376603351225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294388989447531491606911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082P03AtanDown ^ 2)) * q11EdgeS003G028082P03AtanH5)) = N3.frac (13294388989447531491606911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294388989447531491606911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294388989447531491606911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082P03AtanDown ^ 2)) * q11EdgeS003G028082P03AtanH5)) = q11EdgeS003G028082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P03AtanDown ^ 2) 4 1 q11EdgeS003G028082P03AtanH5 q11EdgeS003G028082P03AtanH4 q11EdgeS003G028082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_23b9a979f80a9153 : q11EdgeS003G028082P03AtanH3 = N3.frac (144649421218842975937529349846046963316436529542799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G028082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P03AtanH3_exact : hsum (-q11EdgeS003G028082P03AtanDown ^ 2) 3 3 = q11EdgeS003G028082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G028082P03AtanDown = N3.frac (-20534594965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20534594965 : Int) * (-20534594965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (421669590376603351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanDown) = N3.frac (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P03AtanDown ^ 2) = (q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanDown) := pow_two q11EdgeS003G028082P03AtanDown
  have hBridge8 : (q11EdgeS003G028082P03AtanDown ^ 2) = N3.frac (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P03AtanDown ^ 2)) = N3.frac (-421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P03AtanH3 = N3.frac (144649421218842975937529349846046963316436529542799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_23b9a979f80a9153
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P03AtanH4 = N3.frac (13294388989447531491606911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ee40d33debdab601
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-421669590376603351225 : Int) * (13294388989447531491606911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-5605839559487566376492656123579375642970315975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P03AtanDown ^ 2)) * q11EdgeS003G028082P03AtanH4) = N3.frac (-5605839559487566376492656123579375642970315975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-5605839559487566376492656123579375642970315975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144649421218842975937529349846046963316436529542799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082P03AtanDown ^ 2)) * q11EdgeS003G028082P03AtanH4)) = N3.frac (144649421218842975937529349846046963316436529542799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144649421218842975937529349846046963316436529542799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144649421218842975937529349846046963316436529542799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082P03AtanDown ^ 2)) * q11EdgeS003G028082P03AtanH4)) = q11EdgeS003G028082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P03AtanDown ^ 2) 3 2 q11EdgeS003G028082P03AtanH4 q11EdgeS003G028082P03AtanH3 q11EdgeS003G028082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2fa681f141e0507a : q11EdgeS003G028082P03AtanH2 = N3.frac (1224120044580452529027616514237754157590740322755418740083606913393452610893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G028082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P03AtanH2_exact : hsum (-q11EdgeS003G028082P03AtanDown ^ 2) 2 4 = q11EdgeS003G028082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G028082P03AtanDown = N3.frac (-20534594965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20534594965 : Int) * (-20534594965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (421669590376603351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanDown) = N3.frac (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P03AtanDown ^ 2) = (q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanDown) := pow_two q11EdgeS003G028082P03AtanDown
  have hBridge8 : (q11EdgeS003G028082P03AtanDown ^ 2) = N3.frac (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P03AtanDown ^ 2)) = N3.frac (-421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P03AtanH2 = N3.frac (1224120044580452529027616514237754157590740322755418740083606913393452610893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2fa681f141e0507a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P03AtanH3 = N3.frac (144649421218842975937529349846046963316436529542799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_23b9a979f80a9153
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-421669590376603351225 : Int) * (144649421218842975937529349846046963316436529542799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-60994262193562274721730755417674775541203555877039578933236820466578775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P03AtanDown ^ 2)) * q11EdgeS003G028082P03AtanH3) = N3.frac (-60994262193562274721730755417674775541203555877039578933236820466578775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-60994262193562274721730755417674775541203555877039578933236820466578775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224120044580452529027616514237754157590740322755418740083606913393452610893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082P03AtanDown ^ 2)) * q11EdgeS003G028082P03AtanH3)) = N3.frac (1224120044580452529027616514237754157590740322755418740083606913393452610893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224120044580452529027616514237754157590740322755418740083606913393452610893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224120044580452529027616514237754157590740322755418740083606913393452610893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082P03AtanDown ^ 2)) * q11EdgeS003G028082P03AtanH3)) = q11EdgeS003G028082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P03AtanDown ^ 2) 2 3 q11EdgeS003G028082P03AtanH3 q11EdgeS003G028082P03AtanH2 q11EdgeS003G028082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_004e6ef0e9aa928e : q11EdgeS003G028082P03AtanH1 = N3.frac (493309770458176223263045967530007600487627109864014970924169051423645669401050120368483136134370271) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G028082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P03AtanH1_exact : hsum (-q11EdgeS003G028082P03AtanDown ^ 2) 1 5 = q11EdgeS003G028082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G028082P03AtanDown = N3.frac (-20534594965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20534594965 : Int) * (-20534594965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (421669590376603351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanDown) = N3.frac (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P03AtanDown ^ 2) = (q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanDown) := pow_two q11EdgeS003G028082P03AtanDown
  have hBridge8 : (q11EdgeS003G028082P03AtanDown ^ 2) = N3.frac (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P03AtanDown ^ 2)) = N3.frac (-421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P03AtanH1 = N3.frac (493309770458176223263045967530007600487627109864014970924169051423645669401050120368483136134370271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_004e6ef0e9aa928e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P03AtanH2 = N3.frac (1224120044580452529027616514237754157590740322755418740083606913393452610893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2fa681f141e0507a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-421669590376603351225 : Int) * (1224120044580452529027616514237754157590740322755418740083606913393452610893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-103234839554005770204046595158937985597634800371818933597559983287087254277846686821105947978785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P03AtanDown ^ 2)) * q11EdgeS003G028082P03AtanH2) = N3.frac (-103234839554005770204046595158937985597634800371818933597559983287087254277846686821105947978785) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-103234839554005770204046595158937985597634800371818933597559983287087254277846686821105947978785 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493309770458176223263045967530007600487627109864014970924169051423645669401050120368483136134370271 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082P03AtanDown ^ 2)) * q11EdgeS003G028082P03AtanH2)) = N3.frac (493309770458176223263045967530007600487627109864014970924169051423645669401050120368483136134370271) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493309770458176223263045967530007600487627109864014970924169051423645669401050120368483136134370271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493309770458176223263045967530007600487627109864014970924169051423645669401050120368483136134370271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082P03AtanDown ^ 2)) * q11EdgeS003G028082P03AtanH2)) = q11EdgeS003G028082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P03AtanDown ^ 2) 1 4 q11EdgeS003G028082P03AtanH2 q11EdgeS003G028082P03AtanH1 q11EdgeS003G028082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_527aee5af222b012 : q11EdgeS003G028082P03AtanH0 = N3.frac (1789291151785389777238594324473425220376818589509069288929380528505580691471834757212215606976334862707062037551150401477593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G028082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P03AtanH0_exact : hsum (-q11EdgeS003G028082P03AtanDown ^ 2) 0 6 = q11EdgeS003G028082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G028082P03AtanDown = N3.frac (-20534594965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20534594965 : Int) * (-20534594965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (421669590376603351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanDown) = N3.frac (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P03AtanDown ^ 2) = (q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanDown) := pow_two q11EdgeS003G028082P03AtanDown
  have hBridge8 : (q11EdgeS003G028082P03AtanDown ^ 2) = N3.frac (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P03AtanDown ^ 2)) = N3.frac (-421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P03AtanH0 = N3.frac (1789291151785389777238594324473425220376818589509069288929380528505580691471834757212215606976334862707062037551150401477593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_527aee5af222b012
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P03AtanH1 = N3.frac (493309770458176223263045967530007600487627109864014970924169051423645669401050120368483136134370271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_004e6ef0e9aa928e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-421669590376603351225 : Int) * (493309770458176223263045967530007600487627109864014970924169051423645669401050120368483136134370271 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-208013728837875392957661724662008533667524921582605462266405577088110585836190666128622846800654478018860625963611431975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P03AtanDown ^ 2)) * q11EdgeS003G028082P03AtanH1) = N3.frac (-208013728837875392957661724662008533667524921582605462266405577088110585836190666128622846800654478018860625963611431975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-208013728837875392957661724662008533667524921582605462266405577088110585836190666128622846800654478018860625963611431975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789291151785389777238594324473425220376818589509069288929380528505580691471834757212215606976334862707062037551150401477593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082P03AtanDown ^ 2)) * q11EdgeS003G028082P03AtanH1)) = N3.frac (1789291151785389777238594324473425220376818589509069288929380528505580691471834757212215606976334862707062037551150401477593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789291151785389777238594324473425220376818589509069288929380528505580691471834757212215606976334862707062037551150401477593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789291151785389777238594324473425220376818589509069288929380528505580691471834757212215606976334862707062037551150401477593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082P03AtanDown ^ 2)) * q11EdgeS003G028082P03AtanH1)) = q11EdgeS003G028082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P03AtanDown ^ 2) 0 5 q11EdgeS003G028082P03AtanH1 q11EdgeS003G028082P03AtanH0 q11EdgeS003G028082P03AtanH1_exact hBridge33
theorem q11EdgeS003G028082P03AtanP0_exact : (q11EdgeS003G028082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G028082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G028082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_195d8aa5c257be47 : q11EdgeS003G028082P03AtanP1 = N3.frac (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G028082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P03AtanP1_exact : (q11EdgeS003G028082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G028082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G028082P03AtanP1 = N3.frac (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_195d8aa5c257be47
  have hBridge2 : q11EdgeS003G028082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082P03AtanDown = N3.frac (-20534594965) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20534594965 : Int) * (-20534594965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (421669590376603351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanDown) = N3.frac (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P03AtanDown ^ 2) = (q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanDown) := pow_two q11EdgeS003G028082P03AtanDown
  have hBridge10 : (q11EdgeS003G028082P03AtanDown ^ 2) = N3.frac (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (421669590376603351225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (421669590376603351225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P03AtanP0 * (q11EdgeS003G028082P03AtanDown ^ 2)) = N3.frac (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (421669590376603351225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (421669590376603351225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P03AtanP0 * (q11EdgeS003G028082P03AtanDown ^ 2)) = q11EdgeS003G028082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P03AtanDown ^ 2) 0 q11EdgeS003G028082P03AtanP0 q11EdgeS003G028082P03AtanP1 q11EdgeS003G028082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dc71561f94ff1b7b : q11EdgeS003G028082P03AtanP2 = N3.frac (177805243448372461549173579653900709000625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G028082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P03AtanP2_exact : (q11EdgeS003G028082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G028082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G028082P03AtanP2 = N3.frac (177805243448372461549173579653900709000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dc71561f94ff1b7b
  have hBridge2 : q11EdgeS003G028082P03AtanP1 = N3.frac (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_195d8aa5c257be47
  have hBridge3 : q11EdgeS003G028082P03AtanDown = N3.frac (-20534594965) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20534594965 : Int) * (-20534594965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (421669590376603351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanDown) = N3.frac (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P03AtanDown ^ 2) = (q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanDown) := pow_two q11EdgeS003G028082P03AtanDown
  have hBridge10 : (q11EdgeS003G028082P03AtanDown ^ 2) = N3.frac (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (421669590376603351225 : Int) * (421669590376603351225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (177805243448372461549173579653900709000625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P03AtanP1 * (q11EdgeS003G028082P03AtanDown ^ 2)) = N3.frac (177805243448372461549173579653900709000625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (177805243448372461549173579653900709000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (177805243448372461549173579653900709000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P03AtanP1 * (q11EdgeS003G028082P03AtanDown ^ 2)) = q11EdgeS003G028082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P03AtanDown ^ 2) 1 q11EdgeS003G028082P03AtanP1 q11EdgeS003G028082P03AtanP2 q11EdgeS003G028082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_da58c77515fe8c5c : q11EdgeS003G028082P03AtanP3 = N3.frac (74975064171687452576764832462913879091891336146788895619515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G028082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P03AtanP3_exact : (q11EdgeS003G028082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G028082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G028082P03AtanP3 = N3.frac (74975064171687452576764832462913879091891336146788895619515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da58c77515fe8c5c
  have hBridge2 : q11EdgeS003G028082P03AtanP2 = N3.frac (177805243448372461549173579653900709000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dc71561f94ff1b7b
  have hBridge3 : q11EdgeS003G028082P03AtanDown = N3.frac (-20534594965) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20534594965 : Int) * (-20534594965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (421669590376603351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanDown) = N3.frac (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P03AtanDown ^ 2) = (q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanDown) := pow_two q11EdgeS003G028082P03AtanDown
  have hBridge10 : (q11EdgeS003G028082P03AtanDown ^ 2) = N3.frac (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (177805243448372461549173579653900709000625 : Int) * (421669590376603351225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (74975064171687452576764832462913879091891336146788895619515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P03AtanP2 * (q11EdgeS003G028082P03AtanDown ^ 2)) = N3.frac (74975064171687452576764832462913879091891336146788895619515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74975064171687452576764832462913879091891336146788895619515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (74975064171687452576764832462913879091891336146788895619515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P03AtanP2 * (q11EdgeS003G028082P03AtanDown ^ 2)) = q11EdgeS003G028082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P03AtanDown ^ 2) 2 q11EdgeS003G028082P03AtanP2 q11EdgeS003G028082P03AtanP3 q11EdgeS003G028082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c73f5d581a75d0b0 : q11EdgeS003G028082P03AtanP4 = N3.frac (31614704597734998161555793834748483076246429432139390348857626205270056886250390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G028082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P03AtanP4_exact : (q11EdgeS003G028082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G028082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G028082P03AtanP4 = N3.frac (31614704597734998161555793834748483076246429432139390348857626205270056886250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c73f5d581a75d0b0
  have hBridge2 : q11EdgeS003G028082P03AtanP3 = N3.frac (74975064171687452576764832462913879091891336146788895619515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da58c77515fe8c5c
  have hBridge3 : q11EdgeS003G028082P03AtanDown = N3.frac (-20534594965) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20534594965 : Int) * (-20534594965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (421669590376603351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanDown) = N3.frac (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P03AtanDown ^ 2) = (q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanDown) := pow_two q11EdgeS003G028082P03AtanDown
  have hBridge10 : (q11EdgeS003G028082P03AtanDown ^ 2) = N3.frac (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74975064171687452576764832462913879091891336146788895619515625 : Int) * (421669590376603351225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (31614704597734998161555793834748483076246429432139390348857626205270056886250390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P03AtanP3 * (q11EdgeS003G028082P03AtanDown ^ 2)) = N3.frac (31614704597734998161555793834748483076246429432139390348857626205270056886250390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31614704597734998161555793834748483076246429432139390348857626205270056886250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (31614704597734998161555793834748483076246429432139390348857626205270056886250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P03AtanP3 * (q11EdgeS003G028082P03AtanDown ^ 2)) = q11EdgeS003G028082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P03AtanDown ^ 2) 3 q11EdgeS003G028082P03AtanP3 q11EdgeS003G028082P03AtanP4 q11EdgeS003G028082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_063aaf16d2dbc518 : q11EdgeS003G028082P03AtanP5 = N3.frac (13330959537604235302929401200534046529864243219113752069336920337057684605804962031691879483840322265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G028082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P03AtanP5_exact : (q11EdgeS003G028082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G028082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G028082P03AtanP5 = N3.frac (13330959537604235302929401200534046529864243219113752069336920337057684605804962031691879483840322265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_063aaf16d2dbc518
  have hBridge2 : q11EdgeS003G028082P03AtanP4 = N3.frac (31614704597734998161555793834748483076246429432139390348857626205270056886250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c73f5d581a75d0b0
  have hBridge3 : q11EdgeS003G028082P03AtanDown = N3.frac (-20534594965) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20534594965 : Int) * (-20534594965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (421669590376603351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanDown) = N3.frac (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P03AtanDown ^ 2) = (q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanDown) := pow_two q11EdgeS003G028082P03AtanDown
  have hBridge10 : (q11EdgeS003G028082P03AtanDown ^ 2) = N3.frac (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31614704597734998161555793834748483076246429432139390348857626205270056886250390625 : Int) * (421669590376603351225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (13330959537604235302929401200534046529864243219113752069336920337057684605804962031691879483840322265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P03AtanP4 * (q11EdgeS003G028082P03AtanDown ^ 2)) = N3.frac (13330959537604235302929401200534046529864243219113752069336920337057684605804962031691879483840322265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13330959537604235302929401200534046529864243219113752069336920337057684605804962031691879483840322265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (13330959537604235302929401200534046529864243219113752069336920337057684605804962031691879483840322265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P03AtanP4 * (q11EdgeS003G028082P03AtanDown ^ 2)) = q11EdgeS003G028082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P03AtanDown ^ 2) 4 q11EdgeS003G028082P03AtanP4 q11EdgeS003G028082P03AtanP5 q11EdgeS003G028082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_36da10aab9bf9ac6 : q11EdgeS003G028082P03AtanP6 = N3.frac (5621260247548651519356397826011364732992438376720932039055671774185838436635870538554323618149406785447053441768359619140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G028082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P03AtanP6_exact : (q11EdgeS003G028082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G028082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G028082P03AtanP6 = N3.frac (5621260247548651519356397826011364732992438376720932039055671774185838436635870538554323618149406785447053441768359619140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_36da10aab9bf9ac6
  have hBridge2 : q11EdgeS003G028082P03AtanP5 = N3.frac (13330959537604235302929401200534046529864243219113752069336920337057684605804962031691879483840322265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_063aaf16d2dbc518
  have hBridge3 : q11EdgeS003G028082P03AtanDown = N3.frac (-20534594965) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20534594965 : Int) * (-20534594965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (421669590376603351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanDown) = N3.frac (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P03AtanDown ^ 2) = (q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanDown) := pow_two q11EdgeS003G028082P03AtanDown
  have hBridge10 : (q11EdgeS003G028082P03AtanDown ^ 2) = N3.frac (421669590376603351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13330959537604235302929401200534046529864243219113752069336920337057684605804962031691879483840322265625 : Int) * (421669590376603351225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5621260247548651519356397826011364732992438376720932039055671774185838436635870538554323618149406785447053441768359619140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P03AtanP5 * (q11EdgeS003G028082P03AtanDown ^ 2)) = N3.frac (5621260247548651519356397826011364732992438376720932039055671774185838436635870538554323618149406785447053441768359619140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5621260247548651519356397826011364732992438376720932039055671774185838436635870538554323618149406785447053441768359619140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5621260247548651519356397826011364732992438376720932039055671774185838436635870538554323618149406785447053441768359619140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P03AtanP5 * (q11EdgeS003G028082P03AtanDown ^ 2)) = q11EdgeS003G028082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P03AtanDown ^ 2) 5 q11EdgeS003G028082P03AtanP5 q11EdgeS003G028082P03AtanP6 q11EdgeS003G028082P03AtanP5_exact hBridge19
def q11EdgeS003G028082P03AtanSeries : QI := ⟨((-577444382453060178407195632104347019952198400794303983574819168093080335492809021380232428105771258790305864520555385553666702300429209371108639180304060958185 : Rat) / (9009 * 2 ^ 520)), ((-577444382424936345717238871692736704179380230681056632723587908254049661059520657888782279293087169571489511571699056022998819466917239003523652065467485731351 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G028082P03AtanShifted : QI := ⟨((3336860508063224301117287368810060101291379160716435350138587906092947470684794063722331947207550831196422466885137738148777953947104254291971978873632210032344316645063440899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3336860508076634789604436475089303083533529521974070286636090997169808715299644625243505761672078711193861132633531451917001881112535191781310576698075084211679662590838785533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G028082P03AtanPositive : QI := ⟨((19824512470383862140368532152776095373395903291957856271251691329502808438885057027365100186027808640292815693364321642493227334347196903625793195280539859931805257141307226627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19824512470397272628929406199021679210905425718162290809654993741061674610221045018724219173921860802952612809767125532640882106855890812814436888765537437876184194849714292221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G028082P03AtanValue : QI := ⟨((1478284145509 : Rat) / 1099511627776), ((1478284145511 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9d5013bd6c44aea4 : q11EdgeS003G028082P03AtanSeries.lo = N3.frac (-577444382453060178407195632104347019952198400794303983574819168093080335492809021380232428105771258790305864520555385553666702300429209371108639180304060958185) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_40be6f00b5bda6aa : q11EdgeS003G028082P03AtanSeries.hi = N3.frac (-577444382424936345717238871692736704179380230681056632723587908254049661059520657888782279293087169571489511571699056022998819466917239003523652065467485731351) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P03AtanSeries_exact : atser q11EdgeS003G028082P03AtanRatio = q11EdgeS003G028082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G028082P03AtanRatio q11EdgeS003G028082P03AtanDown q11EdgeS003G028082P03AtanUp q11EdgeS003G028082P03AtanH0 q11EdgeS003G028082P03AtanP6 q11EdgeS003G028082P03AtanSeries
    q11EdgeS003G028082P03AtanDown_exact q11EdgeS003G028082P03AtanUp_exact q11EdgeS003G028082P03AtanH0_exact q11EdgeS003G028082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P03AtanDown = N3.frac (-20534594965) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G028082P03AtanUp = N3.frac (-5133648741) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G028082P03AtanH0 = N3.frac (1789291151785389777238594324473425220376818589509069288929380528505580691471834757212215606976334862707062037551150401477593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_527aee5af222b012
  have hBridge7 : q11EdgeS003G028082P03AtanP6 = N3.frac (5621260247548651519356397826011364732992438376720932039055671774185838436635870538554323618149406785447053441768359619140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_36da10aab9bf9ac6
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-20534594965 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20534594964 rfl
  have hBridge11 : q11EdgeS003G028082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-20534594965 : Int) * (1789291151785389777238594324473425220376818589509069288929380528505580691471834757212215606976334862707062037551150401477593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-36742369076371315680246110619009573806653834410851336042285387641219736241498756444761960039510664745898402386240493964139509778119245 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanH0) = N3.frac (-36742369076371315680246110619009573806653834410851336042285387641219736241498756444761960039510664745898402386240493964139509778119245) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G028082P03AtanDown) = N3.frac (20534594965) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-20534594965) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (20534594965 : Int) * (5621260247548651519356397826011364732992438376720932039055671774185838436635870538554323618149406785447053441768359619140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (115430302376267193081915486838549916278885094473686424259299780968889134935246418699389452148231391194177898879422478131514395751953125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G028082P03AtanDown) * q11EdgeS003G028082P03AtanP6) = N3.frac (115430302376267193081915486838549916278885094473686424259299780968889134935246418699389452148231391194177898879422478131514395751953125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (115430302376267193081915486838549916278885094473686424259299780968889134935246418699389452148231391194177898879422478131514395751953125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (115430302376267193081915486838549916278885094473686424259299780968889134935246418699389452148231391194177898879422478131514395751953125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G028082P03AtanDown) * q11EdgeS003G028082P03AtanP6) / (13 : Rat)) = N3.frac (115430302376267193081915486838549916278885094473686424259299780968889134935246418699389452148231391194177898879422478131514395751953125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-36742369076371315680246110619009573806653834410851336042285387641219736241498756444761960039510664745898402386240493964139509778119245 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (115430302376267193081915486838549916278885094473686424259299780968889134935246418699389452148231391194177898879422478131514395751953125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-577444382453060178407195632104347019952198400794303983574819168093080335492809021380232428105771258790305864520555385553666702300429209371108639180304060958185 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanH0) - (((-q11EdgeS003G028082P03AtanDown) * q11EdgeS003G028082P03AtanP6) / (13 : Rat))) = N3.frac (-577444382453060178407195632104347019952198400794303983574819168093080335492809021380232428105771258790305864520555385553666702300429209371108639180304060958185) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-36742369076371315680246110619009573806653834410851336042285387641219736241498756444761960039510664745898402386240493964139509778119245 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (115430302376267193081915486838549916278885094473686424259299780968889134935246418699389452148231391194177898879422478131514395751953125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-577444382453060178407035645705253513622586865929545753390856633352139806108785631883809547764751007253988510739877936845471571732582329816418360227791853926935 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanH0) + (((-q11EdgeS003G028082P03AtanDown) * q11EdgeS003G028082P03AtanP6) / (13 : Rat))) = N3.frac (-577444382453060178407035645705253513622586865929545753390856633352139806108785631883809547764751007253988510739877936845471571732582329816418360227791853926935) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-5133648741 : Int) * 1099511627776 - (-20534594965 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G028082P03AtanUp - q11EdgeS003G028082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-577444382453060178407035645705253513622586865929545753390856633352139806108785631883809547764751007253988510739877936845471571732582329816418360227791853926935 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-577444382424936345717238871692736704179380230681056632723587908254049661059520657888782279293087169571489511571699056022998819466917239003523652065467485731351 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanH0) + (((-q11EdgeS003G028082P03AtanDown) * q11EdgeS003G028082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G028082P03AtanUp - q11EdgeS003G028082P03AtanDown)) = N3.frac (-577444382424936345717238871692736704179380230681056632723587908254049661059520657888782279293087169571489511571699056022998819466917239003523652065467485731351) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G028082P03AtanSeries.lo = N3.frac (-577444382453060178407195632104347019952198400794303983574819168093080335492809021380232428105771258790305864520555385553666702300429209371108639180304060958185) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d5013bd6c44aea4
  have hBridge53 : q11EdgeS003G028082P03AtanSeries.hi = N3.frac (-577444382424936345717238871692736704179380230681056632723587908254049661059520657888782279293087169571489511571699056022998819466917239003523652065467485731351) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40be6f00b5bda6aa
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-577444382453060178407195632104347019952198400794303983574819168093080335492809021380232428105771258790305864520555385553666702300429209371108639180304060958185 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-577444382453060178407195632104347019952198400794303983574819168093080335492809021380232428105771258790305864520555385553666702300429209371108639180304060958185 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanH0) - (((-q11EdgeS003G028082P03AtanDown) * q11EdgeS003G028082P03AtanP6) / (13 : Rat))) = q11EdgeS003G028082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-577444382424936345717238871692736704179380230681056632723587908254049661059520657888782279293087169571489511571699056022998819466917239003523652065467485731351 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-577444382424936345717238871692736704179380230681056632723587908254049661059520657888782279293087169571489511571699056022998819466917239003523652065467485731351 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G028082P03AtanDown * q11EdgeS003G028082P03AtanH0) + (((-q11EdgeS003G028082P03AtanDown) * q11EdgeS003G028082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G028082P03AtanUp - q11EdgeS003G028082P03AtanDown)) = q11EdgeS003G028082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3dfcee899ae65511 : q11EdgeS003G028082P03AtanShifted.lo = N3.frac (3336860508063224301117287368810060101291379160716435350138587906092947470684794063722331947207550831196422466885137738148777953947104254291971978873632210032344316645063440899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_add053d700b78fd6 : q11EdgeS003G028082P03AtanShifted.hi = N3.frac (3336860508076634789604436475089303083533529521974070286636090997169808715299644625243505761672078711193861132633531451917001881112535191781310576698075084211679662590838785533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P03AtanShifted_exact : atanS q11EdgeS003G028082P03AtanReduced = q11EdgeS003G028082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G028082P03AtanReduced q11EdgeS003G028082P03AtanRatio q11EdgeS003G028082P03AtanIndex q11EdgeS003G028082P03AtanSeries q11EdgeS003G028082P03AtanShifted
    q11EdgeS003G028082P03AtanIndex_exact q11EdgeS003G028082P03AtanRatio_exact q11EdgeS003G028082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G028082P03AtanSeries.lo = N3.frac (-577444382453060178407195632104347019952198400794303983574819168093080335492809021380232428105771258790305864520555385553666702300429209371108639180304060958185) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d5013bd6c44aea4
  have hBridge9 : q11EdgeS003G028082P03AtanSeries.hi = N3.frac (-577444382424936345717238871692736704179380230681056632723587908254049661059520657888782279293087169571489511571699056022998819466917239003523652065467485731351) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40be6f00b5bda6aa
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-577444382453060178407195632104347019952198400794303983574819168093080335492809021380232428105771258790305864520555385553666702300429209371108639180304060958185 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3336860508063224301117287368810060101291379160716435350138587906092947470684794063722331947207550831196422466885137738148777953947104254291971978873632210032344316645063440899 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G028082P03AtanSeries.lo) = N3.frac (3336860508063224301117287368810060101291379160716435350138587906092947470684794063722331947207550831196422466885137738148777953947104254291971978873632210032344316645063440899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-577444382424936345717238871692736704179380230681056632723587908254049661059520657888782279293087169571489511571699056022998819466917239003523652065467485731351 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3336860508076634789604436475089303083533529521974070286636090997169808715299644625243505761672078711193861132633531451917001881112535191781310576698075084211679662590838785533 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G028082P03AtanSeries.hi) = N3.frac (3336860508076634789604436475089303083533529521974070286636090997169808715299644625243505761672078711193861132633531451917001881112535191781310576698075084211679662590838785533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G028082P03AtanShifted.lo = N3.frac (3336860508063224301117287368810060101291379160716435350138587906092947470684794063722331947207550831196422466885137738148777953947104254291971978873632210032344316645063440899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3dfcee899ae65511
  have hBridge21 : q11EdgeS003G028082P03AtanShifted.hi = N3.frac (3336860508076634789604436475089303083533529521974070286636090997169808715299644625243505761672078711193861132633531451917001881112535191781310576698075084211679662590838785533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_add053d700b78fd6
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3336860508063224301117287368810060101291379160716435350138587906092947470684794063722331947207550831196422466885137738148777953947104254291971978873632210032344316645063440899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3336860508063224301117287368810060101291379160716435350138587906092947470684794063722331947207550831196422466885137738148777953947104254291971978873632210032344316645063440899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G028082P03AtanSeries.lo) = q11EdgeS003G028082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3336860508076634789604436475089303083533529521974070286636090997169808715299644625243505761672078711193861132633531451917001881112535191781310576698075084211679662590838785533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3336860508076634789604436475089303083533529521974070286636090997169808715299644625243505761672078711193861132633531451917001881112535191781310576698075084211679662590838785533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G028082P03AtanSeries.hi) = q11EdgeS003G028082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G028082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_168e6399e462e1c2 : q11EdgeS003G028082P03AtanPositive.lo = N3.frac (19824512470383862140368532152776095373395903291957856271251691329502808438885057027365100186027808640292815693364321642493227334347196903625793195280539859931805257141307226627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0fc49cbec2928178 : q11EdgeS003G028082P03AtanPositive.hi = N3.frac (19824512470397272628929406199021679210905425718162290809654993741061674610221045018724219173921860802952612809767125532640882106855890812814436888765537437876184194849714292221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P03AtanPositive_exact : atanP q11EdgeS003G028082P03AtanMagnitude = q11EdgeS003G028082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G028082P03AtanMagnitude q11EdgeS003G028082P03AtanReduced q11EdgeS003G028082P03AtanShifted q11EdgeS003G028082P03AtanPositive
    q11EdgeS003G028082P03AtanReduced_exact q11EdgeS003G028082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P03AtanMagnitude = N3.frac (87860095473480941079) (20229686532500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (20229686532500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20229686532499999999 rfl
  have hInt7 : (1 : Int) * 20229686532500000000 < (87860095473480941079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67630408940980941078 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G028082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G028082P03AtanShifted.lo = N3.frac (3336860508063224301117287368810060101291379160716435350138587906092947470684794063722331947207550831196422466885137738148777953947104254291971978873632210032344316645063440899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3dfcee899ae65511
  have hBridge24 : q11EdgeS003G028082P03AtanShifted.hi = N3.frac (3336860508076634789604436475089303083533529521974070286636090997169808715299644625243505761672078711193861132633531451917001881112535191781310576698075084211679662590838785533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_add053d700b78fd6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3336860508076634789604436475089303083533529521974070286636090997169808715299644625243505761672078711193861132633531451917001881112535191781310576698075084211679662590838785533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19824512470383862140368532152776095373395903291957856271251691329502808438885057027365100186027808640292815693364321642493227334347196903625793195280539859931805257141307226627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G028082P03AtanShifted.hi) = N3.frac (19824512470383862140368532152776095373395903291957856271251691329502808438885057027365100186027808640292815693364321642493227334347196903625793195280539859931805257141307226627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3336860508063224301117287368810060101291379160716435350138587906092947470684794063722331947207550831196422466885137738148777953947104254291971978873632210032344316645063440899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19824512470397272628929406199021679210905425718162290809654993741061674610221045018724219173921860802952612809767125532640882106855890812814436888765537437876184194849714292221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G028082P03AtanShifted.lo) = N3.frac (19824512470397272628929406199021679210905425718162290809654993741061674610221045018724219173921860802952612809767125532640882106855890812814436888765537437876184194849714292221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G028082P03AtanPositive.lo = N3.frac (19824512470383862140368532152776095373395903291957856271251691329502808438885057027365100186027808640292815693364321642493227334347196903625793195280539859931805257141307226627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_168e6399e462e1c2
  have hBridge46 : q11EdgeS003G028082P03AtanPositive.hi = N3.frac (19824512470397272628929406199021679210905425718162290809654993741061674610221045018724219173921860802952612809767125532640882106855890812814436888765537437876184194849714292221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fc49cbec2928178
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19824512470383862140368532152776095373395903291957856271251691329502808438885057027365100186027808640292815693364321642493227334347196903625793195280539859931805257141307226627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19824512470383862140368532152776095373395903291957856271251691329502808438885057027365100186027808640292815693364321642493227334347196903625793195280539859931805257141307226627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G028082P03AtanShifted.hi) = q11EdgeS003G028082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19824512470397272628929406199021679210905425718162290809654993741061674610221045018724219173921860802952612809767125532640882106855890812814436888765537437876184194849714292221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19824512470397272628929406199021679210905425718162290809654993741061674610221045018724219173921860802952612809767125532640882106855890812814436888765537437876184194849714292221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G028082P03AtanShifted.lo) = q11EdgeS003G028082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G028082P03AtanValue_exact : atanI q11EdgeS003G028082P03AtanArgument = q11EdgeS003G028082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G028082P03AtanArgument q11EdgeS003G028082P03AtanMagnitude q11EdgeS003G028082P03AtanPositive q11EdgeS003G028082P03AtanValue
    q11EdgeS003G028082P03AtanMagnitude_exact q11EdgeS003G028082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P03AtanArgument = N3.frac (87860095473480941079) (20229686532500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (20229686532500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20229686532499999999 rfl
  have hInt7 : (0 : Int) * 20229686532500000000 ≤ (87860095473480941079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87860095473480941079 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G028082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082P03AtanPositive.lo = N3.frac (19824512470383862140368532152776095373395903291957856271251691329502808438885057027365100186027808640292815693364321642493227334347196903625793195280539859931805257141307226627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_168e6399e462e1c2
  have hBridge10 : q11EdgeS003G028082P03AtanPositive.hi = N3.frac (19824512470397272628929406199021679210905425718162290809654993741061674610221045018724219173921860802952612809767125532640882106855890812814436888765537437876184194849714292221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fc49cbec2928178
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1478284145509 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19824512470383862140368532152776095373395903291957856271251691329502808438885057027365100186027808640292815693364321642493227334347196903625793195280539859931805257141307226627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8468363445513236255337931748768875355760496978435607386094269870995421142639924928778399398410529884756589262297711913181027396764641930397667087325204905672957197164899991552 rfl
  have hInt13 : (19824512470383862140368532152776095373395903291957856271251691329502808438885057027365100186027808640292815693364321642493227334347196903625793195280539859931805257141307226627 : Int) * 1099511627776 < ((1478284145509 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6276624547754934798136481240591045025399367117965377958133216096593613543264931603693290732471505391129579806354882426679991735346298822611051265201139286327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G028082P03AtanPositive.lo) = N3.frac (1478284145509) 1099511627776 := root129_rdn_cert (1478284145509 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1478284145511 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19824512470397272628929406199021679210905425718162290809654993741061674610221045018724219173921860802952612809767125532640882106855890812814436888765537437876184194849714292221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8468363559083115454656905390980643711015289551484840548942005593979455445188609356965640862255147778828275140398105483249023468396052054755441895840382502813317128443444330495 rfl
  have hInt17 : (19824512470397272628929406199021679210905425718162290809654993741061674610221045018724219173921860802952612809767125532640882106855890812814436888765537437876184194849714292221 : Int) * 1099511627776 ≤ (1478284145511 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6276624434185055598817507598379276670144574544916144795285480373609579240716247175506049268626887497057893928254488856611995663714888698253276456685961689186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G028082P03AtanPositive.hi) = N3.frac (1478284145511) 1099511627776 := root129_rup_cert (1478284145511 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G028082P03AtanValue.lo = N3.frac (1478284145509) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G028082P03AtanValue.hi = N3.frac (1478284145511) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1478284145509 : Int) * 1099511627776 = (1478284145509 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G028082P03AtanPositive.lo) = q11EdgeS003G028082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1478284145511 : Int) * 1099511627776 = (1478284145511 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G028082P03AtanPositive.hi) = q11EdgeS003G028082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G028082P03 : EV := ⟨⟨((-123299435747 : Rat) / 549755813888), ((-123299435737 : Rat) / 549755813888)⟩, ⟨((1228843313389 : Rat) / 2199023255552), ((1228843313411 : Rat) / 2199023255552)⟩, ⟨((1478284145509 : Rat) / 1099511627776), ((1478284145511 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G028082P03AtU_exact : edge q11EdgeS003G028082P03U q11EdgeS003G028082Y = q11EdgeS003G028082P03 := by
  refine q11Edge082_exact q11EdgeS003G028082P03U q11EdgeS003G028082Y q11EdgeS003G028082P03LogArgument q11EdgeS003G028082P03AtanArgument q11EdgeS003G028082P03LogValue q11EdgeS003G028082P03AtanValue q11EdgeS003G028082P03
    q11EdgeS003G028082P03LogArgument_exact q11EdgeS003G028082P03AtanArgument_exact q11EdgeS003G028082P03LogValue_exact q11EdgeS003G028082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P03U = N3.frac (87860095473480941079) (51560764353094761250) := rfl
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
  have hInt17 : 0 < (51560764353094761250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51560764353094761249 rfl
  have hInt18 : (0 : Int) * 51560764353094761250 ≤ (87860095473480941079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87860095473480941079 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G028082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (41248611482475809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41248611482475808 rfl
  have hInt22 : (0 : Int) * 41248611482475809 ≤ (16183749226000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16183749226000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G028082P03LogValue.lo = N3.frac (1228843313389) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G028082P03LogValue.hi = N3.frac (1228843313411) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1228843313389 : Int) * (2199023255552 : Int) = (1228843313389 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P03LogValue.lo) = N3.frac (1228843313389) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1228843313411 : Int) * (2199023255552 : Int) = (1228843313411 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P03LogValue.hi) = N3.frac (1228843313411) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G028082P03AtanValue.lo = N3.frac (1478284145509) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G028082P03AtanValue.hi = N3.frac (1478284145511) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1228843313389 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-970179942163 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P03LogValue.lo) - (1 : Rat)) = N3.frac (-970179942163) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (51560764353094761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (113383319886491953130331176960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (87860095473480941079 : Int) * (-970179942163 : Int) * (113383319886491953130331176960000 : Int) = (-85240102344897397516307030813877 : Int) * 51560764353094761250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P03LogValue.lo) - (1 : Rat))) = N3.frac (-85240102344897397516307030813877) (113383319886491953130331176960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16183749226000000 : Int) * (1478284145509 : Int) * (354322874645287353532284928 : Int) = (186907655435073047859640625 : Int) * 41248611482475809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G028082Y * q11EdgeS003G028082P03AtanValue.lo) = N3.frac (186907655435073047859640625) (354322874645287353532284928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (113383319886491953130331176960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (113383319886491953130331176960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-85240102344897397516307030813877 : Int) * 354322874645287353532284928 + (186907655435073047859640625 : Int) * 113383319886491953130331176960000) * (113383319886491953130331176960000 : Int) = (-25429652605674022201222030813877 : Int) * 113383319886491953130331176960000 * 354322874645287353532284928 := rfl
  have hBridge57 : ((q11EdgeS003G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P03AtanValue.lo)) = N3.frac (-25429652605674022201222030813877) (113383319886491953130331176960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1228843313411 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-970179942141 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P03LogValue.hi) - (1 : Rat)) = N3.frac (-970179942141) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (51560764353094761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (113383319886491953130331176960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (87860095473480941079 : Int) * (-970179942141 : Int) * (113383319886491953130331176960000 : Int) = (-85240102342964475415890450110139 : Int) * 51560764353094761250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P03LogValue.hi) - (1 : Rat))) = N3.frac (-85240102342964475415890450110139) (113383319886491953130331176960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16183749226000000 : Int) * (1478284145511 : Int) * (354322874645287353532284928 : Int) = (186907655435325918941296875 : Int) * 41248611482475809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G028082Y * q11EdgeS003G028082P03AtanValue.hi) = N3.frac (186907655435325918941296875) (354322874645287353532284928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (113383319886491953130331176960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (113383319886491953130331176960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-85240102342964475415890450110139 : Int) * 354322874645287353532284928 + (186907655435325918941296875 : Int) * 113383319886491953130331176960000) * (113383319886491953130331176960000 : Int) = (-25429652603660181354675450110139 : Int) * 113383319886491953130331176960000 * 354322874645287353532284928 := rfl
  have hBridge77 : ((q11EdgeS003G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P03AtanValue.hi)) = N3.frac (-25429652603660181354675450110139) (113383319886491953130331176960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (113383319886491953130331176960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-246598871494 : Int) * 113383319886491953130331176960000 ≤ (-25429652605674022201222030813877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9279812348811224262483218792448 rfl
  have hInt80 : (-25429652605674022201222030813877 : Int) * 1099511627776 < ((-246598871494 : Int)+1) * 113383319886491953130331176960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104103507537680728867847958167551 rfl
  have hBridge81 : (rdn ((q11EdgeS003G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P03AtanValue.lo))) = N3.frac (-246598871494) 1099511627776 := root129_rdn_cert (-246598871494 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (113383319886491953130331176960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-246598871474 : Int)-1) * 113383319886491953130331176960000 < (-25429652603660181354675450110139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69238161773692892560110844379135 rfl
  have hInt84 : (-25429652603660181354675450110139 : Int) * 1099511627776 ≤ (-246598871474 : Int) * 113383319886491953130331176960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44145158112799060570220332580864 rfl
  have hBridge85 : (rup ((q11EdgeS003G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P03AtanValue.hi))) = N3.frac (-246598871474) 1099511627776 := root129_rup_cert (-246598871474 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G028082P03.g.lo = N3.frac (-123299435747) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-246598871494 : Int) * 549755813888 = (-123299435747 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P03AtanValue.lo))) = q11EdgeS003G028082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G028082P03.g.hi = N3.frac (-123299435737) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-246598871474 : Int) * 549755813888 = (-123299435737 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P03AtanValue.hi))) = q11EdgeS003G028082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G028082P03.l.lo = N3.frac (1228843313389) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1228843313389 : Int) * 2199023255552 = (1228843313389 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P03LogValue.lo) = q11EdgeS003G028082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G028082P03.l.hi = N3.frac (1228843313411) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1228843313411 : Int) * 2199023255552 = (1228843313411 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P03LogValue.hi) = q11EdgeS003G028082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G028082P03.a.lo = N3.frac (1478284145509) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1478284145509 : Int) * 1099511627776 = (1478284145509 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G028082P03AtanValue.lo = q11EdgeS003G028082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G028082P03.a.hi = N3.frac (1478284145511) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1478284145511 : Int) * 1099511627776 = (1478284145511 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G028082P03AtanValue.hi = q11EdgeS003G028082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G028082P03_exact : edge (q11EdgeS003G028082X - pinnedEdge 3) q11EdgeS003G028082Y = q11EdgeS003G028082P03 := by
  rw [q11EdgeS003G028082P03U_exact]
  exact q11EdgeS003G028082P03AtU_exact

end Li2Lean.P0.Q11Data
end
