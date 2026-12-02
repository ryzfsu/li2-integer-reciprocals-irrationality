/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G030.Coordinates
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
def q11EdgeS004G030082P02U : Rat := ((8682855729287648601149 : Rat) / 6305973962953478005000)
def q11EdgeS004G030082P02LogArgument : Rat := ((109635273911245014080036102982984976484120201 : Rat) / 39765307621447192390648531926018780025000000)
def q11EdgeS004G030082P02AtanArgument : Rat := ((8682855729287648601149 : Rat) / 5851776678550000000000)
theorem q11EdgeS004G030082P02U_exact : q11EdgeS004G030082X - pinnedEdge 2 = q11EdgeS004G030082P02U := by
  have hBridge1 : q11EdgeS004G030082X = N3.frac (11835842710764387603649) (6305973962953478005000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11835842710764387603649 : Int) * 32 - (16 : Int) * 6305973962953478005000) * (6305973962953478005000 : Int) = (8682855729287648601149 : Int) * 6305973962953478005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G030082X - pinnedEdge 2) = N3.frac (8682855729287648601149) (6305973962953478005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G030082P02U = N3.frac (8682855729287648601149) (6305973962953478005000) := rfl
  have hInt9 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8682855729287648601149 : Int) * 6305973962953478005000 = (8682855729287648601149 : Int) * 6305973962953478005000 := rfl
  have hBridge12 : (q11EdgeS004G030082X - pinnedEdge 2) = q11EdgeS004G030082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G030082P02LogArgument_exact : q11EdgeS004G030082P02U ^ 2 + q11EdgeS004G030082Y ^ 2 = q11EdgeS004G030082P02LogArgument := by
  have hBridge1 : q11EdgeS004G030082P02U = N3.frac (8682855729287648601149) (6305973962953478005000) := rfl
  have hInt2 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8682855729287648601149 : Int) * (8682855729287648601149 : Int) * (39765307621447192390648531926018780025000000 : Int) = (75391983615623344049933602982984976484120201 : Int) * 6305973962953478005000 * 6305973962953478005000 := rfl
  have hBridge6 : (q11EdgeS004G030082P02U * q11EdgeS004G030082P02U) = N3.frac (75391983615623344049933602982984976484120201) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P02U ^ 2) = (q11EdgeS004G030082P02U * q11EdgeS004G030082P02U) := pow_two q11EdgeS004G030082P02U
  have hBridge8 : (q11EdgeS004G030082P02U ^ 2) = N3.frac (75391983615623344049933602982984976484120201) (39765307621447192390648531926018780025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
  have hInt10 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1590612304857887695625941277040751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1170355335710000000 : Int) * (1170355335710000000 : Int) * (1590612304857887695625941277040751201 : Int) = (1369731611824866801204100000000000000 : Int) * 1261194792590695601 * 1261194792590695601 := rfl
  have hBridge14 : (q11EdgeS004G030082Y * q11EdgeS004G030082Y) = N3.frac (1369731611824866801204100000000000000) (1590612304857887695625941277040751201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G030082Y ^ 2) = (q11EdgeS004G030082Y * q11EdgeS004G030082Y) := pow_two q11EdgeS004G030082Y
  have hBridge16 : (q11EdgeS004G030082Y ^ 2) = N3.frac (1369731611824866801204100000000000000) (1590612304857887695625941277040751201) := hBridge15.trans hBridge14
  have hInt17 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1590612304857887695625941277040751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((75391983615623344049933602982984976484120201 : Int) * 1590612304857887695625941277040751201 + (1369731611824866801204100000000000000 : Int) * 39765307621447192390648531926018780025000000) * (39765307621447192390648531926018780025000000 : Int) = (109635273911245014080036102982984976484120201 : Int) * 39765307621447192390648531926018780025000000 * 1590612304857887695625941277040751201 := rfl
  have hBridge21 : ((q11EdgeS004G030082P02U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = N3.frac (109635273911245014080036102982984976484120201) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G030082P02LogArgument = N3.frac (109635273911245014080036102982984976484120201) (39765307621447192390648531926018780025000000) := rfl
  have hInt23 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (109635273911245014080036102982984976484120201 : Int) * 39765307621447192390648531926018780025000000 = (109635273911245014080036102982984976484120201 : Int) * 39765307621447192390648531926018780025000000 := rfl
  have hBridge26 : ((q11EdgeS004G030082P02U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = q11EdgeS004G030082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G030082P02AtanArgument_exact : q11EdgeS004G030082P02U / q11EdgeS004G030082Y = q11EdgeS004G030082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G030082P02U = N3.frac (8682855729287648601149) (6305973962953478005000) := rfl
  have hBridge2 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1170355335710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8682855729287648601149 : Int) * 1261194792590695601 * (5851776678550000000000 : Int) = (8682855729287648601149 : Int) * 6305973962953478005000 * (1170355335710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G030082P02U / q11EdgeS004G030082Y) = N3.frac (8682855729287648601149) (5851776678550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G030082P02AtanArgument = N3.frac (8682855729287648601149) (5851776678550000000000) := rfl
  have hInt10 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8682855729287648601149 : Int) * 5851776678550000000000 = (8682855729287648601149 : Int) * 5851776678550000000000 := rfl
  have hBridge13 : (q11EdgeS004G030082P02U / q11EdgeS004G030082Y) = q11EdgeS004G030082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G030082P02LogK : Int := 2
def q11EdgeS004G030082P02LogDown : Rat := ((757854431979 : Rat) / 1099511627776)
def q11EdgeS004G030082P02LogUp : Rat := ((189463607995 : Rat) / 274877906944)
def q11EdgeS004G030082P02LogY : Rat := ((-341657195797 : Rat) / 1857366059755)
theorem q11EdgeS004G030082P02LogK_exact : logRed q11EdgeS004G030082P02LogArgument = q11EdgeS004G030082P02LogK := by
  have hBridge1 : q11EdgeS004G030082P02LogArgument = N3.frac (109635273911245014080036102982984976484120201) (39765307621447192390648531926018780025000000) := rfl
  have hInt2 : (39765307621447192390648531926018780025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7834401011164241842404930509285353819080199 : Int) * 109635273911245014080036102982984976484120201 + (21599900822250129743831535769441741189164303 : Int) * 39765307621447192390648531926018780025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G030082P02LogArgument.num = (109635273911245014080036102982984976484120201 : Int) ∧ q11EdgeS004G030082P02LogArgument.den = (39765307621447192390648531926018780025000000 : Nat) := N3.canonical hInt2 (-7834401011164241842404930509285353819080199) (21599900822250129743831535769441741189164303) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 109635273911245014080036102982984976484120201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (109635273911245014080036102982984976484120201 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 109635273911245014080036102982984976484120201 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 39765307621447192390648531926018780025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (39765307621447192390648531926018780025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 39765307621447192390648531926018780025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (159061230485788769562594127704075120100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (109635273911245014080036102982984976484120201 : Int) * 1 * (159061230485788769562594127704075120100000000 : Int) = (109635273911245014080036102982984976484120201 : Int) * 39765307621447192390648531926018780025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G030082P02LogArgument / pow2z (2 : Int)) = N3.frac (109635273911245014080036102982984976484120201) (159061230485788769562594127704075120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (159061230485788769562594127704075120100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159061230485788769562594127704075120099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (109635273911245014080036102982984976484120201 : Int) * 3 ≤ (4 : Int) * 159061230485788769562594127704075120100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 307339100209420036010268201867345550947639397 rfl
  have hBridge42 : (q11EdgeS004G030082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (159061230485788769562594127704075120100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159061230485788769562594127704075120099999999 rfl
  have hInt45 : (2 : Int) * 159061230485788769562594127704075120100000000 ≤ (109635273911245014080036102982984976484120201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10783360762157503114920053540804689252360603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G030082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G030082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G030082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 109635273911245014080036102982984976484120201 : Int) - (Nat.log2 39765307621447192390648531926018780025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G030082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G030082P02LogDown_exact : rdn (q11EdgeS004G030082P02LogArgument / pow2z q11EdgeS004G030082P02LogK) = q11EdgeS004G030082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G030082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G030082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P02LogArgument = N3.frac (109635273911245014080036102982984976484120201) (39765307621447192390648531926018780025000000) := rfl
  have hInt10 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (159061230485788769562594127704075120100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109635273911245014080036102982984976484120201 : Int) * 1 * (159061230485788769562594127704075120100000000 : Int) = (109635273911245014080036102982984976484120201 : Int) * 39765307621447192390648531926018780025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P02LogArgument / pow2z q11EdgeS004G030082P02LogK) = N3.frac (109635273911245014080036102982984976484120201) (159061230485788769562594127704075120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (159061230485788769562594127704075120100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (757854431979 : Int) * 159061230485788769562594127704075120100000000 ≤ (109635273911245014080036102982984976484120201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132385393267437798776543178476377938854302976 rfl
  have hInt18 : (109635273911245014080036102982984976484120201 : Int) * 1099511627776 < ((757854431979 : Int)+1) * 159061230485788769562594127704075120100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26675837218350970786050949227697181245697023 rfl
  have hBridge19 : (rdn (q11EdgeS004G030082P02LogArgument / pow2z q11EdgeS004G030082P02LogK)) = N3.frac (757854431979) 1099511627776 := root129_rdn_cert (757854431979 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082P02LogDown = N3.frac (757854431979) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (757854431979 : Int) * 1099511627776 = (757854431979 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G030082P02LogArgument / pow2z q11EdgeS004G030082P02LogK)) = q11EdgeS004G030082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082P02LogUp_exact : rup (q11EdgeS004G030082P02LogArgument / pow2z q11EdgeS004G030082P02LogK) = q11EdgeS004G030082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G030082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G030082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P02LogArgument = N3.frac (109635273911245014080036102982984976484120201) (39765307621447192390648531926018780025000000) := rfl
  have hInt10 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (159061230485788769562594127704075120100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109635273911245014080036102982984976484120201 : Int) * 1 * (159061230485788769562594127704075120100000000 : Int) = (109635273911245014080036102982984976484120201 : Int) * 39765307621447192390648531926018780025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P02LogArgument / pow2z q11EdgeS004G030082P02LogK) = N3.frac (109635273911245014080036102982984976484120201) (159061230485788769562594127704075120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (159061230485788769562594127704075120100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((757854431980 : Int)-1) * 159061230485788769562594127704075120100000000 < (109635273911245014080036102982984976484120201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132385393267437798776543178476377938854302975 rfl
  have hInt18 : (109635273911245014080036102982984976484120201 : Int) * 1099511627776 ≤ (757854431980 : Int) * 159061230485788769562594127704075120100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26675837218350970786050949227697181245697024 rfl
  have hBridge19 : (rup (q11EdgeS004G030082P02LogArgument / pow2z q11EdgeS004G030082P02LogK)) = N3.frac (757854431980) 1099511627776 := root129_rup_cert (757854431980 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082P02LogUp = N3.frac (189463607995) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (757854431980 : Int) * 274877906944 = (189463607995 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G030082P02LogArgument / pow2z q11EdgeS004G030082P02LogK)) = q11EdgeS004G030082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082P02LogY_exact : logCoordinate q11EdgeS004G030082P02LogDown = q11EdgeS004G030082P02LogY := by
  have hBridge1 : q11EdgeS004G030082P02LogDown = N3.frac (757854431979) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((757854431979 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-341657195797 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G030082P02LogDown - (1 : Rat)) = N3.frac (-341657195797) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((757854431979 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1857366059755 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G030082P02LogDown + (1 : Rat)) = N3.frac (1857366059755) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-341657195797 : Int) * 1099511627776 * (1857366059755 : Int) = (-341657195797 : Int) * 1099511627776 * (1857366059755 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G030082P02LogDown - (1 : Rat)) / (q11EdgeS004G030082P02LogDown + (1 : Rat))) = N3.frac (-341657195797) (1857366059755) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G030082P02LogDown = ((q11EdgeS004G030082P02LogDown - (1 : Rat)) / (q11EdgeS004G030082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G030082P02LogDown = N3.frac (-341657195797) (1857366059755) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G030082P02LogY = N3.frac (-341657195797) (1857366059755) := rfl
  have hInt23 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-341657195797 : Int) * 1857366059755 = (-341657195797 : Int) * 1857366059755 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G030082P02LogDown = q11EdgeS004G030082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G030082P02LogH0 : Rat := ((342515301992781530762658140869453411761999708534680061691853295498549359974458826542866591793991872380132645761343413790858012 : Rat) / 338616633311608887814027797410312519809407777844412000979887149474325163762740847897983178902413980590152566494358170830078125)
def q11EdgeS004G030082P02LogH1 : Rat := ((33399132387288374377170638574293911236779833760686788517475373276046040580652835934736534236448695143 : Rat) / 98155191991255000691414279329299467575627711280057589756778047447584465194959352778119180961520703125)
def q11EdgeS004G030082P02LogH2 : Rat := ((5831724145954419324914909303277899100957991870607602985724909404317808061152 : Rat) / 28452358115480175363024982791717772238349347674604157941506866844273848328125)
def q11EdgeS004G030082P02LogH3 : Rat := ((1210082747930931618045937150379728652305193643031103 : Rat) / 8247517690186527601077222001644528013099763169433125)
def q11EdgeS004G030082P02LogH4 : Rat := ((38998462234186782887447156 : Rat) / 341531059313051608835342475)
def q11EdgeS004G030082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082P02LogP1 : Rat := ((116729639439869594465209 : Rat) / 3449808679929814230660025)
def q11EdgeS004G030082P02LogP2 : Rat := ((13625808723761959131485749394089424126711413681 : Rat) / 11901179928119087447441878790251844174747133000625)
def q11EdgeS004G030082P02LogP3 : Rat := ((1590535739401363168932765026800333660392128556348092158590805561124329 : Rat) / 41056793817431710480555530723979469319407428101881901791496200352487515625)
def q11EdgeS004G030082P02LogP4 : Rat := ((185662663376547509490316637806405797349226336438079846705038635913296217597801845037513969761 : Rat) / 141638083681464647462358267430446562158192945570068672087702810169674552950879296938122916250390625)
def q11EdgeS004G030082P02LogP5 : Rat := ((21672335753390272295926299214792517357911828618240305761216322508961772719556601775832320109216429455156183392545049 : Rat) / 488624290492942118057760169423250389335364758794245311659288815980267191576826620343410070566253940245530398981757822265625)
def q11EdgeS004G030082P02LogP6 : Rat := ((2529803938313041050172806919806198285139162684314100656416149696663721125413650871102901259128523197221592264287236386879397250202595700241 : Rat) / 1685660318567098725866799199045889106447292647199772284605755506151123064846918104836579404854070448006944464624956513709464703503698671484619140625)
theorem q11EdgeS004G030082P02LogH6_exact : hsum (q11EdgeS004G030082P02LogY ^ 2) 6 0 = q11EdgeS004G030082P02LogH6 := by
  have hBridge1 : q11EdgeS004G030082P02LogY = N3.frac (-341657195797) (1857366059755) := rfl
  have hInt2 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-341657195797 : Int) * (-341657195797 : Int) * (3449808679929814230660025 : Int) = (116729639439869594465209 : Int) * 1857366059755 * 1857366059755 := rfl
  have hBridge6 : (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogY) = N3.frac (116729639439869594465209) (3449808679929814230660025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P02LogY ^ 2) = (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogY) := pow_two q11EdgeS004G030082P02LogY
  have hBridge8 : (q11EdgeS004G030082P02LogY ^ 2) = N3.frac (116729639439869594465209) (3449808679929814230660025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G030082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G030082P02LogH5_exact : hsum (q11EdgeS004G030082P02LogY ^ 2) 5 1 = q11EdgeS004G030082P02LogH5 := by
  have hBridge1 : q11EdgeS004G030082P02LogY = N3.frac (-341657195797) (1857366059755) := rfl
  have hInt2 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-341657195797 : Int) * (-341657195797 : Int) * (3449808679929814230660025 : Int) = (116729639439869594465209 : Int) * 1857366059755 * 1857366059755 := rfl
  have hBridge6 : (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogY) = N3.frac (116729639439869594465209) (3449808679929814230660025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P02LogY ^ 2) = (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogY) := pow_two q11EdgeS004G030082P02LogY
  have hBridge8 : (q11EdgeS004G030082P02LogY ^ 2) = N3.frac (116729639439869594465209) (3449808679929814230660025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116729639439869594465209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3449808679929814230660025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G030082P02LogY ^ 2) * q11EdgeS004G030082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082P02LogY ^ 2) * q11EdgeS004G030082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082P02LogY ^ 2) * q11EdgeS004G030082P02LogH6)) = q11EdgeS004G030082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P02LogY ^ 2) 5 0 q11EdgeS004G030082P02LogH6 q11EdgeS004G030082P02LogH5 q11EdgeS004G030082P02LogH6_exact hBridge32
theorem q11EdgeS004G030082P02LogH4_exact : hsum (q11EdgeS004G030082P02LogY ^ 2) 4 2 = q11EdgeS004G030082P02LogH4 := by
  have hBridge1 : q11EdgeS004G030082P02LogY = N3.frac (-341657195797) (1857366059755) := rfl
  have hInt2 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-341657195797 : Int) * (-341657195797 : Int) * (3449808679929814230660025 : Int) = (116729639439869594465209 : Int) * 1857366059755 * 1857366059755 := rfl
  have hBridge6 : (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogY) = N3.frac (116729639439869594465209) (3449808679929814230660025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P02LogY ^ 2) = (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogY) := pow_two q11EdgeS004G030082P02LogY
  have hBridge8 : (q11EdgeS004G030082P02LogY ^ 2) = N3.frac (116729639439869594465209) (3449808679929814230660025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P02LogH4 = N3.frac (38998462234186782887447156) (341531059313051608835342475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37947895479227956537260275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116729639439869594465209 : Int) * (1 : Int) * (37947895479227956537260275 : Int) = (116729639439869594465209 : Int) * 3449808679929814230660025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G030082P02LogY ^ 2) * q11EdgeS004G030082P02LogH5) = N3.frac (116729639439869594465209) (37947895479227956537260275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37947895479227956537260275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (341531059313051608835342475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37947895479227956537260275 + (116729639439869594465209 : Int) * 9) * (341531059313051608835342475 : Int) = (38998462234186782887447156 : Int) * 9 * 37947895479227956537260275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082P02LogY ^ 2) * q11EdgeS004G030082P02LogH5)) = N3.frac (38998462234186782887447156) (341531059313051608835342475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (341531059313051608835342475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (341531059313051608835342475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38998462234186782887447156 : Int) * 341531059313051608835342475 = (38998462234186782887447156 : Int) * 341531059313051608835342475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082P02LogY ^ 2) * q11EdgeS004G030082P02LogH5)) = q11EdgeS004G030082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P02LogY ^ 2) 4 1 q11EdgeS004G030082P02LogH5 q11EdgeS004G030082P02LogH4 q11EdgeS004G030082P02LogH5_exact hBridge32
theorem q11EdgeS004G030082P02LogH3_exact : hsum (q11EdgeS004G030082P02LogY ^ 2) 3 3 = q11EdgeS004G030082P02LogH3 := by
  have hBridge1 : q11EdgeS004G030082P02LogY = N3.frac (-341657195797) (1857366059755) := rfl
  have hInt2 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-341657195797 : Int) * (-341657195797 : Int) * (3449808679929814230660025 : Int) = (116729639439869594465209 : Int) * 1857366059755 * 1857366059755 := rfl
  have hBridge6 : (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogY) = N3.frac (116729639439869594465209) (3449808679929814230660025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P02LogY ^ 2) = (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogY) := pow_two q11EdgeS004G030082P02LogY
  have hBridge8 : (q11EdgeS004G030082P02LogY ^ 2) = N3.frac (116729639439869594465209) (3449808679929814230660025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P02LogH3 = N3.frac (1210082747930931618045937150379728652305193643031103) (8247517690186527601077222001644528013099763169433125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P02LogH4 = N3.frac (38998462234186782887447156) (341531059313051608835342475) := rfl
  have hInt19 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (341531059313051608835342475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1178216812883789657296746000234932573299966167061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116729639439869594465209 : Int) * (38998462234186782887447156 : Int) * (1178216812883789657296746000234932573299966167061875 : Int) = (4552276435305994392741592877828011286461067995604 : Int) * 3449808679929814230660025 * 341531059313051608835342475 := rfl
  have hBridge23 : ((q11EdgeS004G030082P02LogY ^ 2) * q11EdgeS004G030082P02LogH4) = N3.frac (4552276435305994392741592877828011286461067995604) (1178216812883789657296746000234932573299966167061875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1178216812883789657296746000234932573299966167061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8247517690186527601077222001644528013099763169433125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1178216812883789657296746000234932573299966167061875 + (4552276435305994392741592877828011286461067995604 : Int) * 7) * (8247517690186527601077222001644528013099763169433125 : Int) = (1210082747930931618045937150379728652305193643031103 : Int) * 7 * 1178216812883789657296746000234932573299966167061875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082P02LogY ^ 2) * q11EdgeS004G030082P02LogH4)) = N3.frac (1210082747930931618045937150379728652305193643031103) (8247517690186527601077222001644528013099763169433125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8247517690186527601077222001644528013099763169433125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8247517690186527601077222001644528013099763169433125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1210082747930931618045937150379728652305193643031103 : Int) * 8247517690186527601077222001644528013099763169433125 = (1210082747930931618045937150379728652305193643031103 : Int) * 8247517690186527601077222001644528013099763169433125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082P02LogY ^ 2) * q11EdgeS004G030082P02LogH4)) = q11EdgeS004G030082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P02LogY ^ 2) 3 2 q11EdgeS004G030082P02LogH4 q11EdgeS004G030082P02LogH3 q11EdgeS004G030082P02LogH4_exact hBridge32
theorem q11EdgeS004G030082P02LogH2_exact : hsum (q11EdgeS004G030082P02LogY ^ 2) 2 4 = q11EdgeS004G030082P02LogH2 := by
  have hBridge1 : q11EdgeS004G030082P02LogY = N3.frac (-341657195797) (1857366059755) := rfl
  have hInt2 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-341657195797 : Int) * (-341657195797 : Int) * (3449808679929814230660025 : Int) = (116729639439869594465209 : Int) * 1857366059755 * 1857366059755 := rfl
  have hBridge6 : (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogY) = N3.frac (116729639439869594465209) (3449808679929814230660025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P02LogY ^ 2) = (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogY) := pow_two q11EdgeS004G030082P02LogY
  have hBridge8 : (q11EdgeS004G030082P02LogY ^ 2) = N3.frac (116729639439869594465209) (3449808679929814230660025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P02LogH2 = N3.frac (5831724145954419324914909303277899100957991870607602985724909404317808061152) (28452358115480175363024982791717772238349347674604157941506866844273848328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P02LogH3 = N3.frac (1210082747930931618045937150379728652305193643031103) (8247517690186527601077222001644528013099763169433125) := rfl
  have hInt19 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8247517690186527601077222001644528013099763169433125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28452358115480175363024982791717772238349347674604157941506866844273848328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116729639439869594465209 : Int) * (1210082747930931618045937150379728652305193643031103 : Int) * (28452358115480175363024982791717772238349347674604157941506866844273848328125 : Int) = (141252522858384252309912744934344653288122335686771397423536035463038395527 : Int) * 3449808679929814230660025 * 8247517690186527601077222001644528013099763169433125 := rfl
  have hBridge23 : ((q11EdgeS004G030082P02LogY ^ 2) * q11EdgeS004G030082P02LogH3) = N3.frac (141252522858384252309912744934344653288122335686771397423536035463038395527) (28452358115480175363024982791717772238349347674604157941506866844273848328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28452358115480175363024982791717772238349347674604157941506866844273848328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28452358115480175363024982791717772238349347674604157941506866844273848328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28452358115480175363024982791717772238349347674604157941506866844273848328125 + (141252522858384252309912744934344653288122335686771397423536035463038395527 : Int) * 5) * (28452358115480175363024982791717772238349347674604157941506866844273848328125 : Int) = (5831724145954419324914909303277899100957991870607602985724909404317808061152 : Int) * 5 * 28452358115480175363024982791717772238349347674604157941506866844273848328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082P02LogY ^ 2) * q11EdgeS004G030082P02LogH3)) = N3.frac (5831724145954419324914909303277899100957991870607602985724909404317808061152) (28452358115480175363024982791717772238349347674604157941506866844273848328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28452358115480175363024982791717772238349347674604157941506866844273848328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28452358115480175363024982791717772238349347674604157941506866844273848328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5831724145954419324914909303277899100957991870607602985724909404317808061152 : Int) * 28452358115480175363024982791717772238349347674604157941506866844273848328125 = (5831724145954419324914909303277899100957991870607602985724909404317808061152 : Int) * 28452358115480175363024982791717772238349347674604157941506866844273848328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082P02LogY ^ 2) * q11EdgeS004G030082P02LogH3)) = q11EdgeS004G030082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P02LogY ^ 2) 2 3 q11EdgeS004G030082P02LogH3 q11EdgeS004G030082P02LogH2 q11EdgeS004G030082P02LogH3_exact hBridge32
theorem q11EdgeS004G030082P02LogH1_exact : hsum (q11EdgeS004G030082P02LogY ^ 2) 1 5 = q11EdgeS004G030082P02LogH1 := by
  have hBridge1 : q11EdgeS004G030082P02LogY = N3.frac (-341657195797) (1857366059755) := rfl
  have hInt2 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-341657195797 : Int) * (-341657195797 : Int) * (3449808679929814230660025 : Int) = (116729639439869594465209 : Int) * 1857366059755 * 1857366059755 := rfl
  have hBridge6 : (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogY) = N3.frac (116729639439869594465209) (3449808679929814230660025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P02LogY ^ 2) = (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogY) := pow_two q11EdgeS004G030082P02LogY
  have hBridge8 : (q11EdgeS004G030082P02LogY ^ 2) = N3.frac (116729639439869594465209) (3449808679929814230660025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P02LogH1 = N3.frac (33399132387288374377170638574293911236779833760686788517475373276046040580652835934736534236448695143) (98155191991255000691414279329299467575627711280057589756778047447584465194959352778119180961520703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P02LogH2 = N3.frac (5831724145954419324914909303277899100957991870607602985724909404317808061152) (28452358115480175363024982791717772238349347674604157941506866844273848328125) := rfl
  have hInt19 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28452358115480175363024982791717772238349347674604157941506866844273848328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (98155191991255000691414279329299467575627711280057589756778047447584465194959352778119180961520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116729639439869594465209 : Int) * (5831724145954419324914909303277899100957991870607602985724909404317808061152 : Int) * (98155191991255000691414279329299467575627711280057589756778047447584465194959352778119180961520703125 : Int) = (680735056870040813365878797860755378237263334000925265216024126851218848999718342030140582608460768 : Int) * 3449808679929814230660025 * 28452358115480175363024982791717772238349347674604157941506866844273848328125 := rfl
  have hBridge23 : ((q11EdgeS004G030082P02LogY ^ 2) * q11EdgeS004G030082P02LogH2) = N3.frac (680735056870040813365878797860755378237263334000925265216024126851218848999718342030140582608460768) (98155191991255000691414279329299467575627711280057589756778047447584465194959352778119180961520703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98155191991255000691414279329299467575627711280057589756778047447584465194959352778119180961520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (98155191991255000691414279329299467575627711280057589756778047447584465194959352778119180961520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 98155191991255000691414279329299467575627711280057589756778047447584465194959352778119180961520703125 + (680735056870040813365878797860755378237263334000925265216024126851218848999718342030140582608460768 : Int) * 3) * (98155191991255000691414279329299467575627711280057589756778047447584465194959352778119180961520703125 : Int) = (33399132387288374377170638574293911236779833760686788517475373276046040580652835934736534236448695143 : Int) * 3 * 98155191991255000691414279329299467575627711280057589756778047447584465194959352778119180961520703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082P02LogY ^ 2) * q11EdgeS004G030082P02LogH2)) = N3.frac (33399132387288374377170638574293911236779833760686788517475373276046040580652835934736534236448695143) (98155191991255000691414279329299467575627711280057589756778047447584465194959352778119180961520703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98155191991255000691414279329299467575627711280057589756778047447584465194959352778119180961520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98155191991255000691414279329299467575627711280057589756778047447584465194959352778119180961520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33399132387288374377170638574293911236779833760686788517475373276046040580652835934736534236448695143 : Int) * 98155191991255000691414279329299467575627711280057589756778047447584465194959352778119180961520703125 = (33399132387288374377170638574293911236779833760686788517475373276046040580652835934736534236448695143 : Int) * 98155191991255000691414279329299467575627711280057589756778047447584465194959352778119180961520703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082P02LogY ^ 2) * q11EdgeS004G030082P02LogH2)) = q11EdgeS004G030082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P02LogY ^ 2) 1 4 q11EdgeS004G030082P02LogH2 q11EdgeS004G030082P02LogH1 q11EdgeS004G030082P02LogH2_exact hBridge32
theorem q11EdgeS004G030082P02LogH0_exact : hsum (q11EdgeS004G030082P02LogY ^ 2) 0 6 = q11EdgeS004G030082P02LogH0 := by
  have hBridge1 : q11EdgeS004G030082P02LogY = N3.frac (-341657195797) (1857366059755) := rfl
  have hInt2 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-341657195797 : Int) * (-341657195797 : Int) * (3449808679929814230660025 : Int) = (116729639439869594465209 : Int) * 1857366059755 * 1857366059755 := rfl
  have hBridge6 : (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogY) = N3.frac (116729639439869594465209) (3449808679929814230660025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P02LogY ^ 2) = (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogY) := pow_two q11EdgeS004G030082P02LogY
  have hBridge8 : (q11EdgeS004G030082P02LogY ^ 2) = N3.frac (116729639439869594465209) (3449808679929814230660025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P02LogH0 = N3.frac (342515301992781530762658140869453411761999708534680061691853295498549359974458826542866591793991872380132645761343413790858012) (338616633311608887814027797410312519809407777844412000979887149474325163762740847897983178902413980590152566494358170830078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P02LogH1 = N3.frac (33399132387288374377170638574293911236779833760686788517475373276046040580652835934736534236448695143) (98155191991255000691414279329299467575627711280057589756778047447584465194959352778119180961520703125) := rfl
  have hInt19 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98155191991255000691414279329299467575627711280057589756778047447584465194959352778119180961520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (338616633311608887814027797410312519809407777844412000979887149474325163762740847897983178902413980590152566494358170830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116729639439869594465209 : Int) * (33399132387288374377170638574293911236779833760686788517475373276046040580652835934736534236448695143 : Int) * (338616633311608887814027797410312519809407777844412000979887149474325163762740847897983178902413980590152566494358170830078125 : Int) = (3898668681172642948630343459140891952591930690268060711966146024224196211717978644883412891577891789980079266985242960779887 : Int) * 3449808679929814230660025 * 98155191991255000691414279329299467575627711280057589756778047447584465194959352778119180961520703125 := rfl
  have hBridge23 : ((q11EdgeS004G030082P02LogY ^ 2) * q11EdgeS004G030082P02LogH1) = N3.frac (3898668681172642948630343459140891952591930690268060711966146024224196211717978644883412891577891789980079266985242960779887) (338616633311608887814027797410312519809407777844412000979887149474325163762740847897983178902413980590152566494358170830078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (338616633311608887814027797410312519809407777844412000979887149474325163762740847897983178902413980590152566494358170830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (338616633311608887814027797410312519809407777844412000979887149474325163762740847897983178902413980590152566494358170830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 338616633311608887814027797410312519809407777844412000979887149474325163762740847897983178902413980590152566494358170830078125 + (3898668681172642948630343459140891952591930690268060711966146024224196211717978644883412891577891789980079266985242960779887 : Int) * 1) * (338616633311608887814027797410312519809407777844412000979887149474325163762740847897983178902413980590152566494358170830078125 : Int) = (342515301992781530762658140869453411761999708534680061691853295498549359974458826542866591793991872380132645761343413790858012 : Int) * 1 * 338616633311608887814027797410312519809407777844412000979887149474325163762740847897983178902413980590152566494358170830078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082P02LogY ^ 2) * q11EdgeS004G030082P02LogH1)) = N3.frac (342515301992781530762658140869453411761999708534680061691853295498549359974458826542866591793991872380132645761343413790858012) (338616633311608887814027797410312519809407777844412000979887149474325163762740847897983178902413980590152566494358170830078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (338616633311608887814027797410312519809407777844412000979887149474325163762740847897983178902413980590152566494358170830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (338616633311608887814027797410312519809407777844412000979887149474325163762740847897983178902413980590152566494358170830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (342515301992781530762658140869453411761999708534680061691853295498549359974458826542866591793991872380132645761343413790858012 : Int) * 338616633311608887814027797410312519809407777844412000979887149474325163762740847897983178902413980590152566494358170830078125 = (342515301992781530762658140869453411761999708534680061691853295498549359974458826542866591793991872380132645761343413790858012 : Int) * 338616633311608887814027797410312519809407777844412000979887149474325163762740847897983178902413980590152566494358170830078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082P02LogY ^ 2) * q11EdgeS004G030082P02LogH1)) = q11EdgeS004G030082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P02LogY ^ 2) 0 5 q11EdgeS004G030082P02LogH1 q11EdgeS004G030082P02LogH0 q11EdgeS004G030082P02LogH1_exact hBridge32
theorem q11EdgeS004G030082P02LogP0_exact : (q11EdgeS004G030082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G030082P02LogP0 := by
  have hBridge1 : q11EdgeS004G030082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G030082P02LogP1_exact : (q11EdgeS004G030082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G030082P02LogP1 := by
  have hBridge1 : q11EdgeS004G030082P02LogP1 = N3.frac (116729639439869594465209) (3449808679929814230660025) := rfl
  have hBridge2 : q11EdgeS004G030082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082P02LogY = N3.frac (-341657195797) (1857366059755) := rfl
  have hInt4 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-341657195797 : Int) * (-341657195797 : Int) * (3449808679929814230660025 : Int) = (116729639439869594465209 : Int) * 1857366059755 * 1857366059755 := rfl
  have hBridge8 : (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogY) = N3.frac (116729639439869594465209) (3449808679929814230660025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P02LogY ^ 2) = (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogY) := pow_two q11EdgeS004G030082P02LogY
  have hBridge10 : (q11EdgeS004G030082P02LogY ^ 2) = N3.frac (116729639439869594465209) (3449808679929814230660025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (116729639439869594465209 : Int) * (3449808679929814230660025 : Int) = (116729639439869594465209 : Int) * 1 * 3449808679929814230660025 := rfl
  have hBridge15 : (q11EdgeS004G030082P02LogP0 * (q11EdgeS004G030082P02LogY ^ 2)) = N3.frac (116729639439869594465209) (3449808679929814230660025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116729639439869594465209 : Int) * 3449808679929814230660025 = (116729639439869594465209 : Int) * 3449808679929814230660025 := rfl
  have hBridge19 : (q11EdgeS004G030082P02LogP0 * (q11EdgeS004G030082P02LogY ^ 2)) = q11EdgeS004G030082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P02LogY ^ 2) 0 q11EdgeS004G030082P02LogP0 q11EdgeS004G030082P02LogP1 q11EdgeS004G030082P02LogP0_exact hBridge19
theorem q11EdgeS004G030082P02LogP2_exact : (q11EdgeS004G030082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G030082P02LogP2 := by
  have hBridge1 : q11EdgeS004G030082P02LogP2 = N3.frac (13625808723761959131485749394089424126711413681) (11901179928119087447441878790251844174747133000625) := rfl
  have hBridge2 : q11EdgeS004G030082P02LogP1 = N3.frac (116729639439869594465209) (3449808679929814230660025) := rfl
  have hBridge3 : q11EdgeS004G030082P02LogY = N3.frac (-341657195797) (1857366059755) := rfl
  have hInt4 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-341657195797 : Int) * (-341657195797 : Int) * (3449808679929814230660025 : Int) = (116729639439869594465209 : Int) * 1857366059755 * 1857366059755 := rfl
  have hBridge8 : (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogY) = N3.frac (116729639439869594465209) (3449808679929814230660025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P02LogY ^ 2) = (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogY) := pow_two q11EdgeS004G030082P02LogY
  have hBridge10 : (q11EdgeS004G030082P02LogY ^ 2) = N3.frac (116729639439869594465209) (3449808679929814230660025) := hBridge9.trans hBridge8
  have hInt11 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11901179928119087447441878790251844174747133000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116729639439869594465209 : Int) * (116729639439869594465209 : Int) * (11901179928119087447441878790251844174747133000625 : Int) = (13625808723761959131485749394089424126711413681 : Int) * 3449808679929814230660025 * 3449808679929814230660025 := rfl
  have hBridge15 : (q11EdgeS004G030082P02LogP1 * (q11EdgeS004G030082P02LogY ^ 2)) = N3.frac (13625808723761959131485749394089424126711413681) (11901179928119087447441878790251844174747133000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11901179928119087447441878790251844174747133000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11901179928119087447441878790251844174747133000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13625808723761959131485749394089424126711413681 : Int) * 11901179928119087447441878790251844174747133000625 = (13625808723761959131485749394089424126711413681 : Int) * 11901179928119087447441878790251844174747133000625 := rfl
  have hBridge19 : (q11EdgeS004G030082P02LogP1 * (q11EdgeS004G030082P02LogY ^ 2)) = q11EdgeS004G030082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P02LogY ^ 2) 1 q11EdgeS004G030082P02LogP1 q11EdgeS004G030082P02LogP2 q11EdgeS004G030082P02LogP1_exact hBridge19
theorem q11EdgeS004G030082P02LogP3_exact : (q11EdgeS004G030082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G030082P02LogP3 := by
  have hBridge1 : q11EdgeS004G030082P02LogP3 = N3.frac (1590535739401363168932765026800333660392128556348092158590805561124329) (41056793817431710480555530723979469319407428101881901791496200352487515625) := rfl
  have hBridge2 : q11EdgeS004G030082P02LogP2 = N3.frac (13625808723761959131485749394089424126711413681) (11901179928119087447441878790251844174747133000625) := rfl
  have hBridge3 : q11EdgeS004G030082P02LogY = N3.frac (-341657195797) (1857366059755) := rfl
  have hInt4 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-341657195797 : Int) * (-341657195797 : Int) * (3449808679929814230660025 : Int) = (116729639439869594465209 : Int) * 1857366059755 * 1857366059755 := rfl
  have hBridge8 : (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogY) = N3.frac (116729639439869594465209) (3449808679929814230660025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P02LogY ^ 2) = (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogY) := pow_two q11EdgeS004G030082P02LogY
  have hBridge10 : (q11EdgeS004G030082P02LogY ^ 2) = N3.frac (116729639439869594465209) (3449808679929814230660025) := hBridge9.trans hBridge8
  have hInt11 : (11901179928119087447441878790251844174747133000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (41056793817431710480555530723979469319407428101881901791496200352487515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13625808723761959131485749394089424126711413681 : Int) * (116729639439869594465209 : Int) * (41056793817431710480555530723979469319407428101881901791496200352487515625 : Int) = (1590535739401363168932765026800333660392128556348092158590805561124329 : Int) * 11901179928119087447441878790251844174747133000625 * 3449808679929814230660025 := rfl
  have hBridge15 : (q11EdgeS004G030082P02LogP2 * (q11EdgeS004G030082P02LogY ^ 2)) = N3.frac (1590535739401363168932765026800333660392128556348092158590805561124329) (41056793817431710480555530723979469319407428101881901791496200352487515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41056793817431710480555530723979469319407428101881901791496200352487515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (41056793817431710480555530723979469319407428101881901791496200352487515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1590535739401363168932765026800333660392128556348092158590805561124329 : Int) * 41056793817431710480555530723979469319407428101881901791496200352487515625 = (1590535739401363168932765026800333660392128556348092158590805561124329 : Int) * 41056793817431710480555530723979469319407428101881901791496200352487515625 := rfl
  have hBridge19 : (q11EdgeS004G030082P02LogP2 * (q11EdgeS004G030082P02LogY ^ 2)) = q11EdgeS004G030082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P02LogY ^ 2) 2 q11EdgeS004G030082P02LogP2 q11EdgeS004G030082P02LogP3 q11EdgeS004G030082P02LogP2_exact hBridge19
theorem q11EdgeS004G030082P02LogP4_exact : (q11EdgeS004G030082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G030082P02LogP4 := by
  have hBridge1 : q11EdgeS004G030082P02LogP4 = N3.frac (185662663376547509490316637806405797349226336438079846705038635913296217597801845037513969761) (141638083681464647462358267430446562158192945570068672087702810169674552950879296938122916250390625) := rfl
  have hBridge2 : q11EdgeS004G030082P02LogP3 = N3.frac (1590535739401363168932765026800333660392128556348092158590805561124329) (41056793817431710480555530723979469319407428101881901791496200352487515625) := rfl
  have hBridge3 : q11EdgeS004G030082P02LogY = N3.frac (-341657195797) (1857366059755) := rfl
  have hInt4 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-341657195797 : Int) * (-341657195797 : Int) * (3449808679929814230660025 : Int) = (116729639439869594465209 : Int) * 1857366059755 * 1857366059755 := rfl
  have hBridge8 : (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogY) = N3.frac (116729639439869594465209) (3449808679929814230660025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P02LogY ^ 2) = (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogY) := pow_two q11EdgeS004G030082P02LogY
  have hBridge10 : (q11EdgeS004G030082P02LogY ^ 2) = N3.frac (116729639439869594465209) (3449808679929814230660025) := hBridge9.trans hBridge8
  have hInt11 : (41056793817431710480555530723979469319407428101881901791496200352487515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (141638083681464647462358267430446562158192945570068672087702810169674552950879296938122916250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1590535739401363168932765026800333660392128556348092158590805561124329 : Int) * (116729639439869594465209 : Int) * (141638083681464647462358267430446562158192945570068672087702810169674552950879296938122916250390625 : Int) = (185662663376547509490316637806405797349226336438079846705038635913296217597801845037513969761 : Int) * 41056793817431710480555530723979469319407428101881901791496200352487515625 * 3449808679929814230660025 := rfl
  have hBridge15 : (q11EdgeS004G030082P02LogP3 * (q11EdgeS004G030082P02LogY ^ 2)) = N3.frac (185662663376547509490316637806405797349226336438079846705038635913296217597801845037513969761) (141638083681464647462358267430446562158192945570068672087702810169674552950879296938122916250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (141638083681464647462358267430446562158192945570068672087702810169674552950879296938122916250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (141638083681464647462358267430446562158192945570068672087702810169674552950879296938122916250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185662663376547509490316637806405797349226336438079846705038635913296217597801845037513969761 : Int) * 141638083681464647462358267430446562158192945570068672087702810169674552950879296938122916250390625 = (185662663376547509490316637806405797349226336438079846705038635913296217597801845037513969761 : Int) * 141638083681464647462358267430446562158192945570068672087702810169674552950879296938122916250390625 := rfl
  have hBridge19 : (q11EdgeS004G030082P02LogP3 * (q11EdgeS004G030082P02LogY ^ 2)) = q11EdgeS004G030082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P02LogY ^ 2) 3 q11EdgeS004G030082P02LogP3 q11EdgeS004G030082P02LogP4 q11EdgeS004G030082P02LogP3_exact hBridge19
theorem q11EdgeS004G030082P02LogP5_exact : (q11EdgeS004G030082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G030082P02LogP5 := by
  have hBridge1 : q11EdgeS004G030082P02LogP5 = N3.frac (21672335753390272295926299214792517357911828618240305761216322508961772719556601775832320109216429455156183392545049) (488624290492942118057760169423250389335364758794245311659288815980267191576826620343410070566253940245530398981757822265625) := rfl
  have hBridge2 : q11EdgeS004G030082P02LogP4 = N3.frac (185662663376547509490316637806405797349226336438079846705038635913296217597801845037513969761) (141638083681464647462358267430446562158192945570068672087702810169674552950879296938122916250390625) := rfl
  have hBridge3 : q11EdgeS004G030082P02LogY = N3.frac (-341657195797) (1857366059755) := rfl
  have hInt4 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-341657195797 : Int) * (-341657195797 : Int) * (3449808679929814230660025 : Int) = (116729639439869594465209 : Int) * 1857366059755 * 1857366059755 := rfl
  have hBridge8 : (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogY) = N3.frac (116729639439869594465209) (3449808679929814230660025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P02LogY ^ 2) = (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogY) := pow_two q11EdgeS004G030082P02LogY
  have hBridge10 : (q11EdgeS004G030082P02LogY ^ 2) = N3.frac (116729639439869594465209) (3449808679929814230660025) := hBridge9.trans hBridge8
  have hInt11 : (141638083681464647462358267430446562158192945570068672087702810169674552950879296938122916250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (488624290492942118057760169423250389335364758794245311659288815980267191576826620343410070566253940245530398981757822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (185662663376547509490316637806405797349226336438079846705038635913296217597801845037513969761 : Int) * (116729639439869594465209 : Int) * (488624290492942118057760169423250389335364758794245311659288815980267191576826620343410070566253940245530398981757822265625 : Int) = (21672335753390272295926299214792517357911828618240305761216322508961772719556601775832320109216429455156183392545049 : Int) * 141638083681464647462358267430446562158192945570068672087702810169674552950879296938122916250390625 * 3449808679929814230660025 := rfl
  have hBridge15 : (q11EdgeS004G030082P02LogP4 * (q11EdgeS004G030082P02LogY ^ 2)) = N3.frac (21672335753390272295926299214792517357911828618240305761216322508961772719556601775832320109216429455156183392545049) (488624290492942118057760169423250389335364758794245311659288815980267191576826620343410070566253940245530398981757822265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (488624290492942118057760169423250389335364758794245311659288815980267191576826620343410070566253940245530398981757822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (488624290492942118057760169423250389335364758794245311659288815980267191576826620343410070566253940245530398981757822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21672335753390272295926299214792517357911828618240305761216322508961772719556601775832320109216429455156183392545049 : Int) * 488624290492942118057760169423250389335364758794245311659288815980267191576826620343410070566253940245530398981757822265625 = (21672335753390272295926299214792517357911828618240305761216322508961772719556601775832320109216429455156183392545049 : Int) * 488624290492942118057760169423250389335364758794245311659288815980267191576826620343410070566253940245530398981757822265625 := rfl
  have hBridge19 : (q11EdgeS004G030082P02LogP4 * (q11EdgeS004G030082P02LogY ^ 2)) = q11EdgeS004G030082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P02LogY ^ 2) 4 q11EdgeS004G030082P02LogP4 q11EdgeS004G030082P02LogP5 q11EdgeS004G030082P02LogP4_exact hBridge19
theorem q11EdgeS004G030082P02LogP6_exact : (q11EdgeS004G030082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G030082P02LogP6 := by
  have hBridge1 : q11EdgeS004G030082P02LogP6 = N3.frac (2529803938313041050172806919806198285139162684314100656416149696663721125413650871102901259128523197221592264287236386879397250202595700241) (1685660318567098725866799199045889106447292647199772284605755506151123064846918104836579404854070448006944464624956513709464703503698671484619140625) := rfl
  have hBridge2 : q11EdgeS004G030082P02LogP5 = N3.frac (21672335753390272295926299214792517357911828618240305761216322508961772719556601775832320109216429455156183392545049) (488624290492942118057760169423250389335364758794245311659288815980267191576826620343410070566253940245530398981757822265625) := rfl
  have hBridge3 : q11EdgeS004G030082P02LogY = N3.frac (-341657195797) (1857366059755) := rfl
  have hInt4 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-341657195797 : Int) * (-341657195797 : Int) * (3449808679929814230660025 : Int) = (116729639439869594465209 : Int) * 1857366059755 * 1857366059755 := rfl
  have hBridge8 : (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogY) = N3.frac (116729639439869594465209) (3449808679929814230660025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P02LogY ^ 2) = (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogY) := pow_two q11EdgeS004G030082P02LogY
  have hBridge10 : (q11EdgeS004G030082P02LogY ^ 2) = N3.frac (116729639439869594465209) (3449808679929814230660025) := hBridge9.trans hBridge8
  have hInt11 : (488624290492942118057760169423250389335364758794245311659288815980267191576826620343410070566253940245530398981757822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1685660318567098725866799199045889106447292647199772284605755506151123064846918104836579404854070448006944464624956513709464703503698671484619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21672335753390272295926299214792517357911828618240305761216322508961772719556601775832320109216429455156183392545049 : Int) * (116729639439869594465209 : Int) * (1685660318567098725866799199045889106447292647199772284605755506151123064846918104836579404854070448006944464624956513709464703503698671484619140625 : Int) = (2529803938313041050172806919806198285139162684314100656416149696663721125413650871102901259128523197221592264287236386879397250202595700241 : Int) * 488624290492942118057760169423250389335364758794245311659288815980267191576826620343410070566253940245530398981757822265625 * 3449808679929814230660025 := rfl
  have hBridge15 : (q11EdgeS004G030082P02LogP5 * (q11EdgeS004G030082P02LogY ^ 2)) = N3.frac (2529803938313041050172806919806198285139162684314100656416149696663721125413650871102901259128523197221592264287236386879397250202595700241) (1685660318567098725866799199045889106447292647199772284605755506151123064846918104836579404854070448006944464624956513709464703503698671484619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1685660318567098725866799199045889106447292647199772284605755506151123064846918104836579404854070448006944464624956513709464703503698671484619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1685660318567098725866799199045889106447292647199772284605755506151123064846918104836579404854070448006944464624956513709464703503698671484619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2529803938313041050172806919806198285139162684314100656416149696663721125413650871102901259128523197221592264287236386879397250202595700241 : Int) * 1685660318567098725866799199045889106447292647199772284605755506151123064846918104836579404854070448006944464624956513709464703503698671484619140625 = (2529803938313041050172806919806198285139162684314100656416149696663721125413650871102901259128523197221592264287236386879397250202595700241 : Int) * 1685660318567098725866799199045889106447292647199772284605755506151123064846918104836579404854070448006944464624956513709464703503698671484619140625 := rfl
  have hBridge19 : (q11EdgeS004G030082P02LogP5 * (q11EdgeS004G030082P02LogY ^ 2)) = q11EdgeS004G030082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P02LogY ^ 2) 5 q11EdgeS004G030082P02LogP5 q11EdgeS004G030082P02LogP6 q11EdgeS004G030082P02LogP5_exact hBridge19
def q11EdgeS004G030082P02LogPositive : QI := ⟨((1115085440431 : Rat) / 1099511627776), ((557542720845 : Rat) / 549755813888)⟩
theorem q11EdgeS004G030082P02LogPositive_exact : logPos q11EdgeS004G030082P02LogArgument q11EdgeS004G030082P02LogK = q11EdgeS004G030082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G030082P02LogArgument q11EdgeS004G030082P02LogK q11EdgeS004G030082P02LogDown q11EdgeS004G030082P02LogUp q11EdgeS004G030082P02LogY q11EdgeS004G030082P02LogH0 q11EdgeS004G030082P02LogP6 q11EdgeS004G030082P02LogPositive
    q11EdgeS004G030082P02LogDown_exact q11EdgeS004G030082P02LogUp_exact q11EdgeS004G030082P02LogY_exact q11EdgeS004G030082P02LogH0_exact q11EdgeS004G030082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P02LogDown = N3.frac (757854431979) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G030082P02LogUp = N3.frac (189463607995) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G030082P02LogY = N3.frac (-341657195797) (1857366059755) := rfl
  have hBridge7 : q11EdgeS004G030082P02LogH0 = N3.frac (342515301992781530762658140869453411761999708534680061691853295498549359974458826542866591793991872380132645761343413790858012) (338616633311608887814027797410312519809407777844412000979887149474325163762740847897983178902413980590152566494358170830078125) := rfl
  have hBridge8 : q11EdgeS004G030082P02LogP6 = N3.frac (2529803938313041050172806919806198285139162684314100656416149696663721125413650871102901259128523197221592264287236386879397250202595700241) (1685660318567098725866799199045889106447292647199772284605755506151123064846918104836579404854070448006944464624956513709464703503698671484619140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (757854431979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 757854431978 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G030082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1857366059755 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1857366059754 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-341657195797 : Int) * 1 < (0 : Int) * 1857366059755 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341657195796 rfl
  have hBridge16 : q11EdgeS004G030082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G030082P02LogY) = N3.frac (341657195797) (1857366059755) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-341657195797) (1857366059755))
  have hInt18 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (338616633311608887814027797410312519809407777844412000979887149474325163762740847897983178902413980590152566494358170830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (628935041981486677058778645292033557921545107914925905704848193823686048955647078339464791209245900786556721983926669192351384670068359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-341657195797 : Int) * (342515301992781530762658140869453411761999708534680061691853295498549359974458826542866591793991872380132645761343413790858012 : Int) * (628935041981486677058778645292033557921545107914925905704848193823686048955647078339464791209245900786556721983926669192351384670068359375 : Int) = (-117022817596416343736422871171210852118739197183090117802205560459947577410262714219271031766209954630005615765714948859299565814510175564 : Int) * 1857366059755 * 338616633311608887814027797410312519809407777844412000979887149474325163762740847897983178902413980590152566494358170830078125 := rfl
  have hBridge22 : (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogH0) = N3.frac (-117022817596416343736422871171210852118739197183090117802205560459947577410262714219271031766209954630005615765714948859299565814510175564) (628935041981486677058778645292033557921545107914925905704848193823686048955647078339464791209245900786556721983926669192351384670068359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (628935041981486677058778645292033557921545107914925905704848193823686048955647078339464791209245900786556721983926669192351384670068359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (628935041981486677058778645292033557921545107914925905704848193823686048955647078339464791209245900786556721983926669192351384670068359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-117022817596416343736422871171210852118739197183090117802205560459947577410262714219271031766209954630005615765714948859299565814510175564 : Int) * (628935041981486677058778645292033557921545107914925905704848193823686048955647078339464791209245900786556721983926669192351384670068359375 : Int) = (-234045635192832687472845742342421704237478394366180235604411120919895154820525428438542063532419909260011231531429897718599131629020351128 : Int) * 1 * 628935041981486677058778645292033557921545107914925905704848193823686048955647078339464791209245900786556721983926669192351384670068359375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogH0)) = N3.frac (-234045635192832687472845742342421704237478394366180235604411120919895154820525428438542063532419909260011231531429897718599131629020351128) (628935041981486677058778645292033557921545107914925905704848193823686048955647078339464791209245900786556721983926669192351384670068359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1685660318567098725866799199045889106447292647199772284605755506151123064846918104836579404854070448006944464624956513709464703503698671484619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3130888263982330228045297725305653005072685710716824382591446548054807112522819632635489497385987748787846033137563463706770095196914144524215229309510498046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (341657195797 : Int) * (2529803938313041050172806919806198285139162684314100656416149696663721125413650871102901259128523197221592264287236386879397250202595700241 : Int) * (3130888263982330228045297725305653005072685710716824382591446548054807112522819632635489497385987748787846033137563463706770095196914144524215229309510498046875 : Int) = (864325719480240375957389194485302764799996540627338788617138681225899126212056908285003544824831683580593994635684892880077068137811637074869657087077 : Int) * 1857366059755 * 1685660318567098725866799199045889106447292647199772284605755506151123064846918104836579404854070448006944464624956513709464703503698671484619140625 := rfl
  have hBridge32 : ((-q11EdgeS004G030082P02LogY) * q11EdgeS004G030082P02LogP6) = N3.frac (864325719480240375957389194485302764799996540627338788617138681225899126212056908285003544824831683580593994635684892880077068137811637074869657087077) (3130888263982330228045297725305653005072685710716824382591446548054807112522819632635489497385987748787846033137563463706770095196914144524215229309510498046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1857366059755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-341657195797 : Int) * (-341657195797 : Int) * (3449808679929814230660025 : Int) = (116729639439869594465209 : Int) * 1857366059755 * 1857366059755 := rfl
  have hBridge37 : (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogY) = N3.frac (116729639439869594465209) (3449808679929814230660025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G030082P02LogY ^ 2) = (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogY) := pow_two q11EdgeS004G030082P02LogY
  have hBridge39 : (q11EdgeS004G030082P02LogY ^ 2) = N3.frac (116729639439869594465209) (3449808679929814230660025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3449808679929814230660025 - (116729639439869594465209 : Int) * 1) * (3449808679929814230660025 : Int) = (3333079040489944636194816 : Int) * 1 * 3449808679929814230660025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G030082P02LogY ^ 2)) = N3.frac (3333079040489944636194816) (3449808679929814230660025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3130888263982330228045297725305653005072685710716824382591446548054807112522819632635489497385987748787846033137563463706770095196914144524215229309510498046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3449808679929814230660025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3024949792580312643113498944432250928333318152096171404809305576907174317919884821951393953322293894509672264466544436126179094800781868876839465779200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3333079040489944636194816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (864325719480240375957389194485302764799996540627338788617138681225899126212056908285003544824831683580593994635684892880077068137811637074869657087077 : Int) * 3449808679929814230660025 * (3024949792580312643113498944432250928333318152096171404809305576907174317919884821951393953322293894509672264466544436126179094800781868876839465779200000000000 : Int) = (864325719480240375957389194485302764799996540627338788617138681225899126212056908285003544824831683580593994635684892880077068137811637074869657087077 : Int) * 3130888263982330228045297725305653005072685710716824382591446548054807112522819632635489497385987748787846033137563463706770095196914144524215229309510498046875 * (3333079040489944636194816 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G030082P02LogY) * q11EdgeS004G030082P02LogP6) / ((1 : Rat) - (q11EdgeS004G030082P02LogY ^ 2))) = N3.frac (864325719480240375957389194485302764799996540627338788617138681225899126212056908285003544824831683580593994635684892880077068137811637074869657087077) (3024949792580312643113498944432250928333318152096171404809305576907174317919884821951393953322293894509672264466544436126179094800781868876839465779200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3024949792580312643113498944432250928333318152096171404809305576907174317919884821951393953322293894509672264466544436126179094800781868876839465779200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1512474896290156321556749472216125464166659076048085702404652788453587158959942410975696976661146947254836132233272218063089547400390934438419732889600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (864325719480240375957389194485302764799996540627338788617138681225899126212056908285003544824831683580593994635684892880077068137811637074869657087077 : Int) * (1512474896290156321556749472216125464166659076048085702404652788453587158959942410975696976661146947254836132233272218063089547400390934438419732889600000000000 : Int) = (864325719480240375957389194485302764799996540627338788617138681225899126212056908285003544824831683580593994635684892880077068137811637074869657087077 : Int) * 1 * 3024949792580312643113498944432250928333318152096171404809305576907174317919884821951393953322293894509672264466544436126179094800781868876839465779200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G030082P02LogY) * q11EdgeS004G030082P02LogP6) / ((1 : Rat) - (q11EdgeS004G030082P02LogY ^ 2)))) = N3.frac (864325719480240375957389194485302764799996540627338788617138681225899126212056908285003544824831683580593994635684892880077068137811637074869657087077) (1512474896290156321556749472216125464166659076048085702404652788453587158959942410975696976661146947254836132233272218063089547400390934438419732889600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G030082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G030082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G030082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G030082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((189463607995 : Int) * 1099511627776 - (757854431979 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G030082P02LogUp - q11EdgeS004G030082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (757854431979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (757854431979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (757854431979 : Int) = (1 : Int) * 1099511627776 * (757854431979 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G030082P02LogUp - q11EdgeS004G030082P02LogDown) / q11EdgeS004G030082P02LogDown) = N3.frac (1) (757854431979) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (628935041981486677058778645292033557921545107914925905704848193823686048955647078339464791209245900786556721983926669192351384670068359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1512474896290156321556749472216125464166659076048085702404652788453587158959942410975696976661146947254836132233272218063089547400390934438419732889600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (69876340208605222055921825616384996444499649313421559451094958826555726743949339387077200321744988963173429309177176474514737089898061171054991659499520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-234045635192832687472845742342421704237478394366180235604411120919895154820525428438542063532419909260011231531429897718599131629020351128 : Int) * 1512474896290156321556749472216125464166659076048085702404652788453587158959942410975696976661146947254836132233272218063089547400390934438419732889600000000000 - (864325719480240375957389194485302764799996540627338788617138681225899126212056908285003544824831683580593994635684892880077068137811637074869657087077 : Int) * 628935041981486677058778645292033557921545107914925905704848193823686048955647078339464791209245900786556721983926669192351384670068359375) * (69876340208605222055921825616384996444499649313421559451094958826555726743949339387077200321744988963173429309177176474514737089898061171054991659499520000000000 : Int) = (-26003086745911394654325430312340658958348851870295895656104907227493382904063447665509054194928436490507513890512683970374744573531964448234238583440290761868039 : Int) * 628935041981486677058778645292033557921545107914925905704848193823686048955647078339464791209245900786556721983926669192351384670068359375 * 1512474896290156321556749472216125464166659076048085702404652788453587158959942410975696976661146947254836132233272218063089547400390934438419732889600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082P02LogY) * q11EdgeS004G030082P02LogP6) / ((1 : Rat) - (q11EdgeS004G030082P02LogY ^ 2))))) = N3.frac (-26003086745911394654325430312340658958348851870295895656104907227493382904063447665509054194928436490507513890512683970374744573531964448234238583440290761868039) (69876340208605222055921825616384996444499649313421559451094958826555726743949339387077200321744988963173429309177176474514737089898061171054991659499520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G030082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (69876340208605222055921825616384996444499649313421559451094958826555726743949339387077200321744988963173429309177176474514737089898061171054991659499520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3411930674248301858199307891425048654516584439131912082572996036452916344919401337259628921960204539217452602987166820044664896967678768117919514624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-26003086745911394654325430312340658958348851870295895656104907227493382904063447665509054194928436490507513890512683970374744573531964448234238583440290761868039 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 69876340208605222055921825616384996444499649313421559451094958826555726743949339387077200321744988963173429309177176474514737089898061171054991659499520000000000) * (3411930674248301858199307891425048654516584439131912082572996036452916344919401337259628921960204539217452602987166820044664896967678768117919514624000000000000000000000 : Int) = (3460258284227202442696124019568733605719799421538178052659003098329936235641793405692868898781064609289708909148687685668461936936995413944972832949242948000038431031541 : Int) * 69876340208605222055921825616384996444499649313421559451094958826555726743949339387077200321744988963173429309177176474514737089898061171054991659499520000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082P02LogY) * q11EdgeS004G030082P02LogP6) / ((1 : Rat) - (q11EdgeS004G030082P02LogY ^ 2))))) + ((q11EdgeS004G030082P02LogK : Rat) * L2.lo)) = N3.frac (3460258284227202442696124019568733605719799421538178052659003098329936235641793405692868898781064609289708909148687685668461936936995413944972832949242948000038431031541) (3411930674248301858199307891425048654516584439131912082572996036452916344919401337259628921960204539217452602987166820044664896967678768117919514624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (628935041981486677058778645292033557921545107914925905704848193823686048955647078339464791209245900786556721983926669192351384670068359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1512474896290156321556749472216125464166659076048085702404652788453587158959942410975696976661146947254836132233272218063089547400390934438419732889600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (349381701043026110279609128081924982222498246567107797255474794132778633719746696935386001608724944815867146545885882372573685449490305855274958297497600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-234045635192832687472845742342421704237478394366180235604411120919895154820525428438542063532419909260011231531429897718599131629020351128 : Int) * 1512474896290156321556749472216125464166659076048085702404652788453587158959942410975696976661146947254836132233272218063089547400390934438419732889600000000000 + (864325719480240375957389194485302764799996540627338788617138681225899126212056908285003544824831683580593994635684892880077068137811637074869657087077 : Int) * 628935041981486677058778645292033557921545107914925905704848193823686048955647078339464791209245900786556721983926669192351384670068359375) * (349381701043026110279609128081924982222498246567107797255474794132778633719746696935386001608724944815867146545885882372573685449490305855274958297497600000000000 : Int) = (-130015433330238490871756097869389486939534382013881076510694015796348843793951842017574979346970544743465331638328994330187302357064216761502216588611672235110621 : Int) * 628935041981486677058778645292033557921545107914925905704848193823686048955647078339464791209245900786556721983926669192351384670068359375 * 1512474896290156321556749472216125464166659076048085702404652788453587158959942410975696976661146947254836132233272218063089547400390934438419732889600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082P02LogY) * q11EdgeS004G030082P02LogP6) / ((1 : Rat) - (q11EdgeS004G030082P02LogY ^ 2))))) = N3.frac (-130015433330238490871756097869389486939534382013881076510694015796348843793951842017574979346970544743465331638328994330187302357064216761502216588611672235110621) (349381701043026110279609128081924982222498246567107797255474794132778633719746696935386001608724944815867146545885882372573685449490305855274958297497600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (349381701043026110279609128081924982222498246567107797255474794132778633719746696935386001608724944815867146545885882372573685449490305855274958297497600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (757854431979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (349381701043026110279609128081924982222498246567107797255474794132778633719746696935386001608724944815867146545885882372573685449490305855274958297497600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-130015433330238490871756097869389486939534382013881076510694015796348843793951842017574979346970544743465331638328994330187302357064216761502216588611672235110621 : Int) * 757854431979 + (1 : Int) * 349381701043026110279609128081924982222498246567107797255474794132778633719746696935386001608724944815867146545885882372573685449490305855274958297497600000000000) * (349381701043026110279609128081924982222498246567107797255474794132778633719746696935386001608724944815867146545885882372573685449490305855274958297497600000000000 : Int) = (-130015433329777476610573143660889916976657374056444053283424315953743531312481138952753908984348942394343253014465472743436167759629616666697180325597272235110621 : Int) * 349381701043026110279609128081924982222498246567107797255474794132778633719746696935386001608724944815867146545885882372573685449490305855274958297497600000000000 * 757854431979 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082P02LogY) * q11EdgeS004G030082P02LogP6) / ((1 : Rat) - (q11EdgeS004G030082P02LogY ^ 2))))) + ((q11EdgeS004G030082P02LogUp - q11EdgeS004G030082P02LogDown) / q11EdgeS004G030082P02LogDown)) = N3.frac (-130015433329777476610573143660889916976657374056444053283424315953743531312481138952753908984348942394343253014465472743436167759629616666697180325597272235110621) (349381701043026110279609128081924982222498246567107797255474794132778633719746696935386001608724944815867146545885882372573685449490305855274958297497600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G030082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (349381701043026110279609128081924982222498246567107797255474794132778633719746696935386001608724944815867146545885882372573685449490305855274958297497600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3411930674248301858199307891425048654516584439131912082572996036452916344919401337259628921960204539217452602987166820044664896967678768117919514624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-130015433329777476610573143660889916976657374056444053283424315953743531312481138952753908984348942394343253014465472743436167759629616666697180325597272235110621 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 349381701043026110279609128081924982222498246567107797255474794132778633719746696935386001608724944815867146545885882372573685449490305855274958297497600000000000) * (3411930674248301858199307891425048654516584439131912082572996036452916344919401337259628921960204539217452602987166820044664896967678768117919514624000000000000000000000 : Int) = (3460258288131299089783553426823610852161655901530358472205343104939873723945963805722721625907360834407532038458408359477732341244827223898284941958062891222109953654539 : Int) * 349381701043026110279609128081924982222498246567107797255474794132778633719746696935386001608724944815867146545885882372573685449490305855274958297497600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082P02LogY) * q11EdgeS004G030082P02LogP6) / ((1 : Rat) - (q11EdgeS004G030082P02LogY ^ 2))))) + ((q11EdgeS004G030082P02LogUp - q11EdgeS004G030082P02LogDown) / q11EdgeS004G030082P02LogDown)) + ((q11EdgeS004G030082P02LogK : Rat) * L2.hi)) = N3.frac (3460258288131299089783553426823610852161655901530358472205343104939873723945963805722721625907360834407532038458408359477732341244827223898284941958062891222109953654539) (3411930674248301858199307891425048654516584439131912082572996036452916344919401337259628921960204539217452602987166820044664896967678768117919514624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3411930674248301858199307891425048654516584439131912082572996036452916344919401337259628921960204539217452602987166820044664896967678768117919514624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1115085440431 : Int) * 3411930674248301858199307891425048654516584439131912082572996036452916344919401337259628921960204539217452602987166820044664896967678768117919514624000000000000000000000 ≤ (3460258284227202442696124019568733605719799421538178052659003098329936235641793405692868898781064609289708909148687685668461936936995413944972832949242948000038431031541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1833756583487734192916057192660929424456048505338616690858024091944826194265340974512524338214745979470595913201935220884371622786206340207455179467179014046755707682816 rfl
  have hInt115 : (3460258284227202442696124019568733605719799421538178052659003098329936235641793405692868898781064609289708909148687685668461936936995413944972832949242948000038431031541 : Int) * 1099511627776 < ((1115085440431 : Int)+1) * 3411930674248301858199307891425048654516584439131912082572996036452916344919401337259628921960204539217452602987166820044664896967678768117919514624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1578174090760567665283250698764119230060535933793295391714971944508090150654060362747104583745458559746856689785231599160293274181472427910464335156820985953244292317183 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082P02LogY) * q11EdgeS004G030082P02LogP6) / ((1 : Rat) - (q11EdgeS004G030082P02LogY ^ 2))))) + ((q11EdgeS004G030082P02LogK : Rat) * L2.lo))) = N3.frac (1115085440431) 1099511627776 := root129_rdn_cert (1115085440431 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3411930674248301858199307891425048654516584439131912082572996036452916344919401337259628921960204539217452602987166820044664896967678768117919514624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1115085441690 : Int)-1) * 3411930674248301858199307891425048654516584439131912082572996036452916344919401337259628921960204539217452602987166820044664896967678768117919514624000000000000000000000 < (3460258288131299089783553426823610852161655901530358472205343104939873723945963805722721625907360834407532038458408359477732341244827223898284941958062891222109953654539 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2224627813047313536487634730300044498168692924264124944871977497099422631758909698086053725539281940908334675256508404141727184444791586723875495466937103954095860875263 rfl
  have hInt119 : (3460258288131299089783553426823610852161655901530358472205343104939873723945963805722721625907360834407532038458408359477732341244827223898284941958062891222109953654539 : Int) * 1099511627776 ≤ (1115085441690 : Int) * 3411930674248301858199307891425048654516584439131912082572996036452916344919401337259628921960204539217452602987166820044664896967678768117919514624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1187302861200988321711673161125004156347891514867787137701018539353493713160491639173575196420922598309117927730658415902937712522887181394044019157062896045904139124736 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082P02LogY) * q11EdgeS004G030082P02LogP6) / ((1 : Rat) - (q11EdgeS004G030082P02LogY ^ 2))))) + ((q11EdgeS004G030082P02LogUp - q11EdgeS004G030082P02LogDown) / q11EdgeS004G030082P02LogDown)) + ((q11EdgeS004G030082P02LogK : Rat) * L2.hi))) = N3.frac (1115085441690) 1099511627776 := root129_rup_cert (1115085441690 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G030082P02LogPositive.lo = N3.frac (1115085440431) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G030082P02LogPositive.hi = N3.frac (557542720845) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1115085440431 : Int) * 1099511627776 = (1115085440431 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082P02LogY) * q11EdgeS004G030082P02LogP6) / ((1 : Rat) - (q11EdgeS004G030082P02LogY ^ 2))))) + ((q11EdgeS004G030082P02LogK : Rat) * L2.lo))) = q11EdgeS004G030082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1115085441690 : Int) * 549755813888 = (557542720845 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G030082P02LogY * q11EdgeS004G030082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082P02LogY) * q11EdgeS004G030082P02LogP6) / ((1 : Rat) - (q11EdgeS004G030082P02LogY ^ 2))))) + ((q11EdgeS004G030082P02LogUp - q11EdgeS004G030082P02LogDown) / q11EdgeS004G030082P02LogDown)) + ((q11EdgeS004G030082P02LogK : Rat) * L2.hi))) = q11EdgeS004G030082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G030082P02LogValue : QI := ⟨((1115085440431 : Rat) / 1099511627776), ((557542720845 : Rat) / 549755813888)⟩
theorem q11EdgeS004G030082P02LogValue_exact : logI q11EdgeS004G030082P02LogArgument = q11EdgeS004G030082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G030082P02LogArgument q11EdgeS004G030082P02LogK q11EdgeS004G030082P02LogPositive q11EdgeS004G030082P02LogValue q11EdgeS004G030082P02LogK_exact q11EdgeS004G030082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P02LogArgument = N3.frac (109635273911245014080036102982984976484120201) (39765307621447192390648531926018780025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (39765307621447192390648531926018780025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39765307621447192390648531926018780024999999 rfl
  have hInt7 : (0 : Int) * 39765307621447192390648531926018780025000000 < (109635273911245014080036102982984976484120201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109635273911245014080036102982984976484120200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G030082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082P02LogPositive.lo = N3.frac (1115085440431) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G030082P02LogPositive.hi = N3.frac (557542720845) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G030082P02LogValue.lo = N3.frac (1115085440431) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G030082P02LogValue.hi = N3.frac (557542720845) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1115085440431 : Int) * 1099511627776 = (1115085440431 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G030082P02LogPositive.lo = q11EdgeS004G030082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (557542720845 : Int) * 549755813888 = (557542720845 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G030082P02LogPositive.hi = q11EdgeS004G030082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G030082P02AtanMagnitude : Rat := ((8682855729287648601149 : Rat) / 5851776678550000000000)
def q11EdgeS004G030082P02AtanReduced : Rat := ((5851776678550000000000 : Rat) / 8682855729287648601149)
def q11EdgeS004G030082P02AtanRatio : Rat := ((-2641460473662945803447 : Rat) / 52286752952800594404596)
def q11EdgeS004G030082P02AtanDown : Rat := ((-55545933551 : Rat) / 1099511627776)
def q11EdgeS004G030082P02AtanUp : Rat := ((-27772966775 : Rat) / 549755813888)
def q11EdgeS004G030082P02AtanIndex : Nat := 3
theorem q11EdgeS004G030082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G030082P02AtanArgument = q11EdgeS004G030082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G030082P02AtanArgument = N3.frac (8682855729287648601149) (5851776678550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt5 : (0 : Int) * 5851776678550000000000 ≤ (8682855729287648601149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8682855729287648601149 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G030082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G030082P02AtanMagnitude = N3.frac (8682855729287648601149) (5851776678550000000000) := rfl
  have hInt8 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8682855729287648601149 : Int) * 5851776678550000000000 = (8682855729287648601149 : Int) * 5851776678550000000000 := rfl
  have hBridge11 : q11EdgeS004G030082P02AtanArgument = q11EdgeS004G030082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G030082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G030082P02AtanMagnitude = q11EdgeS004G030082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G030082P02AtanMagnitude = N3.frac (8682855729287648601149) (5851776678550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt5 : (1 : Int) * 5851776678550000000000 < (8682855729287648601149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2831079050737648601148 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G030082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8682855729287648601149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8682855729287648601149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5851776678550000000000 * (8682855729287648601149 : Int) = (5851776678550000000000 : Int) * 1 * (8682855729287648601149 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G030082P02AtanMagnitude) = N3.frac (5851776678550000000000) (8682855729287648601149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G030082P02AtanReduced = N3.frac (5851776678550000000000) (8682855729287648601149) := rfl
  have hInt14 : (8682855729287648601149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8682855729287648601149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5851776678550000000000 : Int) * 8682855729287648601149 = (5851776678550000000000 : Int) * 8682855729287648601149 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G030082P02AtanMagnitude) = q11EdgeS004G030082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G030082P02AtanIndex_exact : atIdx q11EdgeS004G030082P02AtanReduced = q11EdgeS004G030082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G030082P02AtanReduced = N3.frac (5851776678550000000000) (8682855729287648601149) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8682855729287648601149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8682855729287648601148 rfl
  have hInt12 : (1 : Int) * 8682855729287648601149 ≤ (5851776678550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38131357699112351398851 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (8682855729287648601149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8682855729287648601148 rfl
  have hInt24 : (3 : Int) * 8682855729287648601149 ≤ (5851776678550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20765646240537054196553 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (8682855729287648601149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8682855729287648601148 rfl
  have hInt36 : (5 : Int) * 8682855729287648601149 ≤ (5851776678550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3399934781961756994255 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082P02AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G030082P02AtanIndex]
theorem q11EdgeS004G030082P02AtanRatio_exact : (q11EdgeS004G030082P02AtanReduced - (q11EdgeS004G030082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G030082P02AtanReduced * ((q11EdgeS004G030082P02AtanIndex : Rat) / 4)) = q11EdgeS004G030082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G030082P02AtanReduced = N3.frac (5851776678550000000000) (8682855729287648601149) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G030082P02AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G030082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G030082P02AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G030082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8682855729287648601149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34731422917150594404596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5851776678550000000000 : Int) * 4 - (3 : Int) * 8682855729287648601149) * (34731422917150594404596 : Int) = (-2641460473662945803447 : Int) * 8682855729287648601149 * 4 := rfl
  have hBridge16 : (q11EdgeS004G030082P02AtanReduced - ((q11EdgeS004G030082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2641460473662945803447) (34731422917150594404596) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8682855729287648601149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8682855729287648601149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5851776678550000000000 : Int) * (3 : Int) * (8682855729287648601149 : Int) = (4388832508912500000000 : Int) * 8682855729287648601149 * 4 := rfl
  have hBridge22 : (q11EdgeS004G030082P02AtanReduced * ((q11EdgeS004G030082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (4388832508912500000000) (8682855729287648601149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8682855729287648601149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8682855729287648601149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8682855729287648601149 + (4388832508912500000000 : Int) * 1) * (8682855729287648601149 : Int) = (13071688238200148601149 : Int) * 1 * 8682855729287648601149 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G030082P02AtanReduced * ((q11EdgeS004G030082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (13071688238200148601149) (8682855729287648601149) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34731422917150594404596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8682855729287648601149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52286752952800594404596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13071688238200148601149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2641460473662945803447 : Int) * 8682855729287648601149 * (52286752952800594404596 : Int) = (-2641460473662945803447 : Int) * 34731422917150594404596 * (13071688238200148601149 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G030082P02AtanReduced - ((q11EdgeS004G030082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082P02AtanReduced * ((q11EdgeS004G030082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2641460473662945803447) (52286752952800594404596) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G030082P02AtanRatio = N3.frac (-2641460473662945803447) (52286752952800594404596) := rfl
  have hInt35 : (52286752952800594404596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (52286752952800594404596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2641460473662945803447 : Int) * 52286752952800594404596 = (-2641460473662945803447 : Int) * 52286752952800594404596 := rfl
  have hBridge38 : ((q11EdgeS004G030082P02AtanReduced - ((q11EdgeS004G030082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082P02AtanReduced * ((q11EdgeS004G030082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G030082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G030082P02AtanDown_exact : rdn q11EdgeS004G030082P02AtanRatio = q11EdgeS004G030082P02AtanDown := by
  have hBridge1 : q11EdgeS004G030082P02AtanRatio = N3.frac (-2641460473662945803447) (52286752952800594404596) := rfl
  have hInt2 : 0 < (52286752952800594404596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-55545933551 : Int) * 52286752952800594404596 ≤ (-2641460473662945803447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10705338627712703256524 rfl
  have hInt4 : (-2641460473662945803447 : Int) * 1099511627776 < ((-55545933551 : Int)+1) * 52286752952800594404596 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41581414325087891148071 rfl
  have hBridge5 : (rdn q11EdgeS004G030082P02AtanRatio) = N3.frac (-55545933551) 1099511627776 := root129_rdn_cert (-55545933551 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082P02AtanDown = N3.frac (-55545933551) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-55545933551 : Int) * 1099511627776 = (-55545933551 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G030082P02AtanRatio) = q11EdgeS004G030082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G030082P02AtanUp_exact : rup q11EdgeS004G030082P02AtanRatio = q11EdgeS004G030082P02AtanUp := by
  have hBridge1 : q11EdgeS004G030082P02AtanRatio = N3.frac (-2641460473662945803447) (52286752952800594404596) := rfl
  have hInt2 : 0 < (52286752952800594404596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-55545933550 : Int)-1) * 52286752952800594404596 < (-2641460473662945803447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10705338627712703256523 rfl
  have hInt4 : (-2641460473662945803447 : Int) * 1099511627776 ≤ (-55545933550 : Int) * 52286752952800594404596 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41581414325087891148072 rfl
  have hBridge5 : (rup q11EdgeS004G030082P02AtanRatio) = N3.frac (-55545933550) 1099511627776 := root129_rup_cert (-55545933550 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082P02AtanUp = N3.frac (-27772966775) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-55545933550 : Int) * 549755813888 = (-27772966775 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G030082P02AtanRatio) = q11EdgeS004G030082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G030082P02AtanH0 : Rat := ((8939895701253006900438513221594694846196597682280093376642077293432224055521871663873513775706666167956419195728705449217253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G030082P02AtanH1 : Rat := ((2463294118963852845335696073244271624535552371999216000701748545443506653685950774693218879412595387 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G030082P02AtanH2 : Rat := ((1222197360961236577105884170924262148595222965252892399872221276335925277093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G030082P02AtanH3 : Rat := ((144402054884573856484926796761852007606373009409535 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G030082P02AtanH4 : Rat := ((13270415859154451954541527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G030082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082P02AtanP1 : Rat := ((3085350734052107469601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G030082P02AtanP2 : Rat := ((9519389152115878395163371262656219139099201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G030082P02AtanP3 : Rat := ((29370654308208394340436016873456260543982103829467740006630888801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G030082P02AtanP4 : Rat := ((90618769829421462179752159133421948780589568493211185657561793579643420510625718838401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G030082P02AtanP5 : Rat := ((279590688012104477925818158916336620431661328802463155644686261702833883285460022924015242278194753138948001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G030082P02AtanP6 : Rat := ((862635334492280315129423263366603381688692475211520906464790615361232632613727160325117144140029901162073701957528166291227217601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G030082P02AtanH6_exact : hsum (-q11EdgeS004G030082P02AtanDown ^ 2) 6 0 = q11EdgeS004G030082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G030082P02AtanDown = N3.frac (-55545933551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55545933551 : Int) * (-55545933551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3085350734052107469601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanDown) = N3.frac (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P02AtanDown ^ 2) = (q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanDown) := pow_two q11EdgeS004G030082P02AtanDown
  have hBridge8 : (q11EdgeS004G030082P02AtanDown ^ 2) = N3.frac (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P02AtanDown ^ 2)) = N3.frac (-3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G030082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G030082P02AtanH5_exact : hsum (-q11EdgeS004G030082P02AtanDown ^ 2) 5 1 = q11EdgeS004G030082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G030082P02AtanDown = N3.frac (-55545933551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55545933551 : Int) * (-55545933551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3085350734052107469601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanDown) = N3.frac (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P02AtanDown ^ 2) = (q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanDown) := pow_two q11EdgeS004G030082P02AtanDown
  have hBridge8 : (q11EdgeS004G030082P02AtanDown ^ 2) = N3.frac (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P02AtanDown ^ 2)) = N3.frac (-3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3085350734052107469601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P02AtanDown ^ 2)) * q11EdgeS004G030082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082P02AtanDown ^ 2)) * q11EdgeS004G030082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082P02AtanDown ^ 2)) * q11EdgeS004G030082P02AtanH6)) = q11EdgeS004G030082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P02AtanDown ^ 2) 5 0 q11EdgeS004G030082P02AtanH6 q11EdgeS004G030082P02AtanH5 q11EdgeS004G030082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cb6cf7bcf2d5c304 : q11EdgeS004G030082P02AtanH4 = N3.frac (13270415859154451954541527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G030082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P02AtanH4_exact : hsum (-q11EdgeS004G030082P02AtanDown ^ 2) 4 2 = q11EdgeS004G030082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G030082P02AtanDown = N3.frac (-55545933551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55545933551 : Int) * (-55545933551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3085350734052107469601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanDown) = N3.frac (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P02AtanDown ^ 2) = (q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanDown) := pow_two q11EdgeS004G030082P02AtanDown
  have hBridge8 : (q11EdgeS004G030082P02AtanDown ^ 2) = N3.frac (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P02AtanDown ^ 2)) = N3.frac (-3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P02AtanH4 = N3.frac (13270415859154451954541527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cb6cf7bcf2d5c304
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3085350734052107469601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3085350734052107469601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P02AtanDown ^ 2)) * q11EdgeS004G030082P02AtanH5) = N3.frac (-3085350734052107469601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3085350734052107469601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13270415859154451954541527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082P02AtanDown ^ 2)) * q11EdgeS004G030082P02AtanH5)) = N3.frac (13270415859154451954541527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13270415859154451954541527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13270415859154451954541527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082P02AtanDown ^ 2)) * q11EdgeS004G030082P02AtanH5)) = q11EdgeS004G030082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P02AtanDown ^ 2) 4 1 q11EdgeS004G030082P02AtanH5 q11EdgeS004G030082P02AtanH4 q11EdgeS004G030082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_963fa5e35ca62b62 : q11EdgeS004G030082P02AtanH3 = N3.frac (144402054884573856484926796761852007606373009409535) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G030082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P02AtanH3_exact : hsum (-q11EdgeS004G030082P02AtanDown ^ 2) 3 3 = q11EdgeS004G030082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G030082P02AtanDown = N3.frac (-55545933551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55545933551 : Int) * (-55545933551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3085350734052107469601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanDown) = N3.frac (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P02AtanDown ^ 2) = (q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanDown) := pow_two q11EdgeS004G030082P02AtanDown
  have hBridge8 : (q11EdgeS004G030082P02AtanDown ^ 2) = N3.frac (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P02AtanDown ^ 2)) = N3.frac (-3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P02AtanH3 = N3.frac (144402054884573856484926796761852007606373009409535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_963fa5e35ca62b62
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P02AtanH4 = N3.frac (13270415859154451954541527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cb6cf7bcf2d5c304
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3085350734052107469601 : Int) * (13270415859154451954541527 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-40943887312218916748285953865715905652044620727 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P02AtanDown ^ 2)) * q11EdgeS004G030082P02AtanH4) = N3.frac (-40943887312218916748285953865715905652044620727) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-40943887312218916748285953865715905652044620727 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144402054884573856484926796761852007606373009409535 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082P02AtanDown ^ 2)) * q11EdgeS004G030082P02AtanH4)) = N3.frac (144402054884573856484926796761852007606373009409535) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144402054884573856484926796761852007606373009409535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144402054884573856484926796761852007606373009409535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082P02AtanDown ^ 2)) * q11EdgeS004G030082P02AtanH4)) = q11EdgeS004G030082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P02AtanDown ^ 2) 3 2 q11EdgeS004G030082P02AtanH4 q11EdgeS004G030082P02AtanH3 q11EdgeS004G030082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f6d2239fbe76756d : q11EdgeS004G030082P02AtanH2 = N3.frac (1222197360961236577105884170924262148595222965252892399872221276335925277093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G030082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P02AtanH2_exact : hsum (-q11EdgeS004G030082P02AtanDown ^ 2) 2 4 = q11EdgeS004G030082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G030082P02AtanDown = N3.frac (-55545933551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55545933551 : Int) * (-55545933551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3085350734052107469601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanDown) = N3.frac (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P02AtanDown ^ 2) = (q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanDown) := pow_two q11EdgeS004G030082P02AtanDown
  have hBridge8 : (q11EdgeS004G030082P02AtanDown ^ 2) = N3.frac (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P02AtanDown ^ 2)) = N3.frac (-3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P02AtanH2 = N3.frac (1222197360961236577105884170924262148595222965252892399872221276335925277093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f6d2239fbe76756d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P02AtanH3 = N3.frac (144402054884573856484926796761852007606373009409535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_963fa5e35ca62b62
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3085350734052107469601 : Int) * (144402054884573856484926796761852007606373009409535 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-445530986036752659068199418116076574644675056382307621210364231972045535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P02AtanDown ^ 2)) * q11EdgeS004G030082P02AtanH3) = N3.frac (-445530986036752659068199418116076574644675056382307621210364231972045535) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-445530986036752659068199418116076574644675056382307621210364231972045535 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222197360961236577105884170924262148595222965252892399872221276335925277093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082P02AtanDown ^ 2)) * q11EdgeS004G030082P02AtanH3)) = N3.frac (1222197360961236577105884170924262148595222965252892399872221276335925277093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222197360961236577105884170924262148595222965252892399872221276335925277093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222197360961236577105884170924262148595222965252892399872221276335925277093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082P02AtanDown ^ 2)) * q11EdgeS004G030082P02AtanH3)) = q11EdgeS004G030082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P02AtanDown ^ 2) 2 3 q11EdgeS004G030082P02AtanH3 q11EdgeS004G030082P02AtanH2 q11EdgeS004G030082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4aca757dafd878bb : q11EdgeS004G030082P02AtanH1 = N3.frac (2463294118963852845335696073244271624535552371999216000701748545443506653685950774693218879412595387) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G030082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P02AtanH1_exact : hsum (-q11EdgeS004G030082P02AtanDown ^ 2) 1 5 = q11EdgeS004G030082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G030082P02AtanDown = N3.frac (-55545933551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55545933551 : Int) * (-55545933551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3085350734052107469601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanDown) = N3.frac (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P02AtanDown ^ 2) = (q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanDown) := pow_two q11EdgeS004G030082P02AtanDown
  have hBridge8 : (q11EdgeS004G030082P02AtanDown ^ 2) = N3.frac (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P02AtanDown ^ 2)) = N3.frac (-3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P02AtanH1 = N3.frac (2463294118963852845335696073244271624535552371999216000701748545443506653685950774693218879412595387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4aca757dafd878bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P02AtanH2 = N3.frac (1222197360961236577105884170924262148595222965252892399872221276335925277093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f6d2239fbe76756d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3085350734052107469601 : Int) * (1222197360961236577105884170924262148595222965252892399872221276335925277093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3770907524798299830553997381561067830571351322717948587084511591157129590689060583302330999149893 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P02AtanDown ^ 2)) * q11EdgeS004G030082P02AtanH2) = N3.frac (-3770907524798299830553997381561067830571351322717948587084511591157129590689060583302330999149893) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3770907524798299830553997381561067830571351322717948587084511591157129590689060583302330999149893 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463294118963852845335696073244271624535552371999216000701748545443506653685950774693218879412595387 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082P02AtanDown ^ 2)) * q11EdgeS004G030082P02AtanH2)) = N3.frac (2463294118963852845335696073244271624535552371999216000701748545443506653685950774693218879412595387) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463294118963852845335696073244271624535552371999216000701748545443506653685950774693218879412595387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463294118963852845335696073244271624535552371999216000701748545443506653685950774693218879412595387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082P02AtanDown ^ 2)) * q11EdgeS004G030082P02AtanH2)) = q11EdgeS004G030082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P02AtanDown ^ 2) 1 4 q11EdgeS004G030082P02AtanH2 q11EdgeS004G030082P02AtanH1 q11EdgeS004G030082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_591adcfef46a648e : q11EdgeS004G030082P02AtanH0 = N3.frac (8939895701253006900438513221594694846196597682280093376642077293432224055521871663873513775706666167956419195728705449217253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G030082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P02AtanH0_exact : hsum (-q11EdgeS004G030082P02AtanDown ^ 2) 0 6 = q11EdgeS004G030082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G030082P02AtanDown = N3.frac (-55545933551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55545933551 : Int) * (-55545933551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3085350734052107469601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanDown) = N3.frac (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P02AtanDown ^ 2) = (q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanDown) := pow_two q11EdgeS004G030082P02AtanDown
  have hBridge8 : (q11EdgeS004G030082P02AtanDown ^ 2) = N3.frac (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P02AtanDown ^ 2)) = N3.frac (-3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P02AtanH0 = N3.frac (8939895701253006900438513221594694846196597682280093376642077293432224055521871663873513775706666167956419195728705449217253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_591adcfef46a648e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P02AtanH1 = N3.frac (2463294118963852845335696073244271624535552371999216000701748545443506653685950774693218879412595387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4aca757dafd878bb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3085350734052107469601 : Int) * (2463294118963852845335696073244271624535552371999216000701748545443506653685950774693218879412595387 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-7600126318131362719246709395741298355832889873166095316157376981119954766483075518207373409011417968985295156864615330587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P02AtanDown ^ 2)) * q11EdgeS004G030082P02AtanH1) = N3.frac (-7600126318131362719246709395741298355832889873166095316157376981119954766483075518207373409011417968985295156864615330587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-7600126318131362719246709395741298355832889873166095316157376981119954766483075518207373409011417968985295156864615330587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8939895701253006900438513221594694846196597682280093376642077293432224055521871663873513775706666167956419195728705449217253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082P02AtanDown ^ 2)) * q11EdgeS004G030082P02AtanH1)) = N3.frac (8939895701253006900438513221594694846196597682280093376642077293432224055521871663873513775706666167956419195728705449217253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8939895701253006900438513221594694846196597682280093376642077293432224055521871663873513775706666167956419195728705449217253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8939895701253006900438513221594694846196597682280093376642077293432224055521871663873513775706666167956419195728705449217253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082P02AtanDown ^ 2)) * q11EdgeS004G030082P02AtanH1)) = q11EdgeS004G030082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P02AtanDown ^ 2) 0 5 q11EdgeS004G030082P02AtanH1 q11EdgeS004G030082P02AtanH0 q11EdgeS004G030082P02AtanH1_exact hBridge33
theorem q11EdgeS004G030082P02AtanP0_exact : (q11EdgeS004G030082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G030082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G030082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1eabf088968a2adf : q11EdgeS004G030082P02AtanP1 = N3.frac (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G030082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P02AtanP1_exact : (q11EdgeS004G030082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G030082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G030082P02AtanP1 = N3.frac (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1eabf088968a2adf
  have hBridge2 : q11EdgeS004G030082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082P02AtanDown = N3.frac (-55545933551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55545933551 : Int) * (-55545933551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3085350734052107469601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanDown) = N3.frac (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P02AtanDown ^ 2) = (q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanDown) := pow_two q11EdgeS004G030082P02AtanDown
  have hBridge10 : (q11EdgeS004G030082P02AtanDown ^ 2) = N3.frac (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3085350734052107469601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3085350734052107469601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P02AtanP0 * (q11EdgeS004G030082P02AtanDown ^ 2)) = N3.frac (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3085350734052107469601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3085350734052107469601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P02AtanP0 * (q11EdgeS004G030082P02AtanDown ^ 2)) = q11EdgeS004G030082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P02AtanDown ^ 2) 0 q11EdgeS004G030082P02AtanP0 q11EdgeS004G030082P02AtanP1 q11EdgeS004G030082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_87b73af1b7a25fe6 : q11EdgeS004G030082P02AtanP2 = N3.frac (9519389152115878395163371262656219139099201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G030082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P02AtanP2_exact : (q11EdgeS004G030082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G030082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G030082P02AtanP2 = N3.frac (9519389152115878395163371262656219139099201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_87b73af1b7a25fe6
  have hBridge2 : q11EdgeS004G030082P02AtanP1 = N3.frac (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1eabf088968a2adf
  have hBridge3 : q11EdgeS004G030082P02AtanDown = N3.frac (-55545933551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55545933551 : Int) * (-55545933551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3085350734052107469601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanDown) = N3.frac (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P02AtanDown ^ 2) = (q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanDown) := pow_two q11EdgeS004G030082P02AtanDown
  have hBridge10 : (q11EdgeS004G030082P02AtanDown ^ 2) = N3.frac (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3085350734052107469601 : Int) * (3085350734052107469601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (9519389152115878395163371262656219139099201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P02AtanP1 * (q11EdgeS004G030082P02AtanDown ^ 2)) = N3.frac (9519389152115878395163371262656219139099201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9519389152115878395163371262656219139099201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (9519389152115878395163371262656219139099201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P02AtanP1 * (q11EdgeS004G030082P02AtanDown ^ 2)) = q11EdgeS004G030082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P02AtanDown ^ 2) 1 q11EdgeS004G030082P02AtanP1 q11EdgeS004G030082P02AtanP2 q11EdgeS004G030082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0fc46376e690cbc0 : q11EdgeS004G030082P02AtanP3 = N3.frac (29370654308208394340436016873456260543982103829467740006630888801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G030082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P02AtanP3_exact : (q11EdgeS004G030082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G030082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G030082P02AtanP3 = N3.frac (29370654308208394340436016873456260543982103829467740006630888801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0fc46376e690cbc0
  have hBridge2 : q11EdgeS004G030082P02AtanP2 = N3.frac (9519389152115878395163371262656219139099201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_87b73af1b7a25fe6
  have hBridge3 : q11EdgeS004G030082P02AtanDown = N3.frac (-55545933551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55545933551 : Int) * (-55545933551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3085350734052107469601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanDown) = N3.frac (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P02AtanDown ^ 2) = (q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanDown) := pow_two q11EdgeS004G030082P02AtanDown
  have hBridge10 : (q11EdgeS004G030082P02AtanDown ^ 2) = N3.frac (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9519389152115878395163371262656219139099201 : Int) * (3085350734052107469601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (29370654308208394340436016873456260543982103829467740006630888801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P02AtanP2 * (q11EdgeS004G030082P02AtanDown ^ 2)) = N3.frac (29370654308208394340436016873456260543982103829467740006630888801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29370654308208394340436016873456260543982103829467740006630888801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (29370654308208394340436016873456260543982103829467740006630888801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P02AtanP2 * (q11EdgeS004G030082P02AtanDown ^ 2)) = q11EdgeS004G030082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P02AtanDown ^ 2) 2 q11EdgeS004G030082P02AtanP2 q11EdgeS004G030082P02AtanP3 q11EdgeS004G030082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_645bf5342de38428 : q11EdgeS004G030082P02AtanP4 = N3.frac (90618769829421462179752159133421948780589568493211185657561793579643420510625718838401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G030082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P02AtanP4_exact : (q11EdgeS004G030082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G030082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G030082P02AtanP4 = N3.frac (90618769829421462179752159133421948780589568493211185657561793579643420510625718838401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_645bf5342de38428
  have hBridge2 : q11EdgeS004G030082P02AtanP3 = N3.frac (29370654308208394340436016873456260543982103829467740006630888801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0fc46376e690cbc0
  have hBridge3 : q11EdgeS004G030082P02AtanDown = N3.frac (-55545933551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55545933551 : Int) * (-55545933551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3085350734052107469601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanDown) = N3.frac (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P02AtanDown ^ 2) = (q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanDown) := pow_two q11EdgeS004G030082P02AtanDown
  have hBridge10 : (q11EdgeS004G030082P02AtanDown ^ 2) = N3.frac (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29370654308208394340436016873456260543982103829467740006630888801 : Int) * (3085350734052107469601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (90618769829421462179752159133421948780589568493211185657561793579643420510625718838401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P02AtanP3 * (q11EdgeS004G030082P02AtanDown ^ 2)) = N3.frac (90618769829421462179752159133421948780589568493211185657561793579643420510625718838401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90618769829421462179752159133421948780589568493211185657561793579643420510625718838401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (90618769829421462179752159133421948780589568493211185657561793579643420510625718838401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P02AtanP3 * (q11EdgeS004G030082P02AtanDown ^ 2)) = q11EdgeS004G030082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P02AtanDown ^ 2) 3 q11EdgeS004G030082P02AtanP3 q11EdgeS004G030082P02AtanP4 q11EdgeS004G030082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_307dd60354b86647 : q11EdgeS004G030082P02AtanP5 = N3.frac (279590688012104477925818158916336620431661328802463155644686261702833883285460022924015242278194753138948001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G030082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P02AtanP5_exact : (q11EdgeS004G030082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G030082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G030082P02AtanP5 = N3.frac (279590688012104477925818158916336620431661328802463155644686261702833883285460022924015242278194753138948001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_307dd60354b86647
  have hBridge2 : q11EdgeS004G030082P02AtanP4 = N3.frac (90618769829421462179752159133421948780589568493211185657561793579643420510625718838401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_645bf5342de38428
  have hBridge3 : q11EdgeS004G030082P02AtanDown = N3.frac (-55545933551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55545933551 : Int) * (-55545933551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3085350734052107469601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanDown) = N3.frac (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P02AtanDown ^ 2) = (q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanDown) := pow_two q11EdgeS004G030082P02AtanDown
  have hBridge10 : (q11EdgeS004G030082P02AtanDown ^ 2) = N3.frac (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (90618769829421462179752159133421948780589568493211185657561793579643420510625718838401 : Int) * (3085350734052107469601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (279590688012104477925818158916336620431661328802463155644686261702833883285460022924015242278194753138948001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P02AtanP4 * (q11EdgeS004G030082P02AtanDown ^ 2)) = N3.frac (279590688012104477925818158916336620431661328802463155644686261702833883285460022924015242278194753138948001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (279590688012104477925818158916336620431661328802463155644686261702833883285460022924015242278194753138948001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (279590688012104477925818158916336620431661328802463155644686261702833883285460022924015242278194753138948001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P02AtanP4 * (q11EdgeS004G030082P02AtanDown ^ 2)) = q11EdgeS004G030082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P02AtanDown ^ 2) 4 q11EdgeS004G030082P02AtanP4 q11EdgeS004G030082P02AtanP5 q11EdgeS004G030082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fda0ff385fb305d2 : q11EdgeS004G030082P02AtanP6 = N3.frac (862635334492280315129423263366603381688692475211520906464790615361232632613727160325117144140029901162073701957528166291227217601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G030082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P02AtanP6_exact : (q11EdgeS004G030082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G030082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G030082P02AtanP6 = N3.frac (862635334492280315129423263366603381688692475211520906464790615361232632613727160325117144140029901162073701957528166291227217601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fda0ff385fb305d2
  have hBridge2 : q11EdgeS004G030082P02AtanP5 = N3.frac (279590688012104477925818158916336620431661328802463155644686261702833883285460022924015242278194753138948001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_307dd60354b86647
  have hBridge3 : q11EdgeS004G030082P02AtanDown = N3.frac (-55545933551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55545933551 : Int) * (-55545933551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3085350734052107469601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanDown) = N3.frac (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P02AtanDown ^ 2) = (q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanDown) := pow_two q11EdgeS004G030082P02AtanDown
  have hBridge10 : (q11EdgeS004G030082P02AtanDown ^ 2) = N3.frac (3085350734052107469601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (279590688012104477925818158916336620431661328802463155644686261702833883285460022924015242278194753138948001 : Int) * (3085350734052107469601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (862635334492280315129423263366603381688692475211520906464790615361232632613727160325117144140029901162073701957528166291227217601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P02AtanP5 * (q11EdgeS004G030082P02AtanDown ^ 2)) = N3.frac (862635334492280315129423263366603381688692475211520906464790615361232632613727160325117144140029901162073701957528166291227217601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (862635334492280315129423263366603381688692475211520906464790615361232632613727160325117144140029901162073701957528166291227217601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (862635334492280315129423263366603381688692475211520906464790615361232632613727160325117144140029901162073701957528166291227217601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P02AtanP5 * (q11EdgeS004G030082P02AtanDown ^ 2)) = q11EdgeS004G030082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P02AtanDown ^ 2) 5 q11EdgeS004G030082P02AtanP5 q11EdgeS004G030082P02AtanP6 q11EdgeS004G030082P02AtanP5_exact hBridge19
def q11EdgeS004G030082P02AtanSeries : QI := ⟨((-7804188088435006789095732355172357209146961594000052303176679623927186578038754742917758127725244623564679059406417607678887504522272163575540875842737185034279 : Rat) / (45045 * 2 ^ 520)), ((-7804188088294387293589665653731448464886036472987183436305959392958851117618447187997468014145777250962422581843102994892134078232700336779008293294313380179929 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G030082P02AtanShifted : QI := ⟨((8744150748777327970589610554361376226646476295422175511373383516535543706139543228546504070628628170059235613576156096964329464622116015495290744041317682653505011571680169609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((8744150748790738490729369532894281843556133295178052009176754096018176634654347530588492110592115898276950574348681142645446482602966850763470986820395920469802418583874482551 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G030082P02AtanPositive : QI := ⟨((14417222229669758439243599094971116613373299518753874548711028230654440519530354122020113837107771453209726251649171951764782732856765244643632785158219023673682501148271529609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((14417222229683168959457083013470363085550328583456550648420198130619078374766295853900047050500783464089799663076107173825330596180879051611118123597851965255023499923097563511 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G030082P02AtanValue : QI := ⟨((537535313321 : Rat) / 549755813888), ((268767656661 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_a26efecc1e376052 : q11EdgeS004G030082P02AtanSeries.lo = N3.frac (-7804188088435006789095732355172357209146961594000052303176679623927186578038754742917758127725244623564679059406417607678887504522272163575540875842737185034279) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2760b3e5af37e676 : q11EdgeS004G030082P02AtanSeries.hi = N3.frac (-7804188088294387293589665653731448464886036472987183436305959392958851117618447187997468014145777250962422581843102994892134078232700336779008293294313380179929) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P02AtanSeries_exact : atser q11EdgeS004G030082P02AtanRatio = q11EdgeS004G030082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G030082P02AtanRatio q11EdgeS004G030082P02AtanDown q11EdgeS004G030082P02AtanUp q11EdgeS004G030082P02AtanH0 q11EdgeS004G030082P02AtanP6 q11EdgeS004G030082P02AtanSeries
    q11EdgeS004G030082P02AtanDown_exact q11EdgeS004G030082P02AtanUp_exact q11EdgeS004G030082P02AtanH0_exact q11EdgeS004G030082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P02AtanDown = N3.frac (-55545933551) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G030082P02AtanUp = N3.frac (-27772966775) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G030082P02AtanH0 = N3.frac (8939895701253006900438513221594694846196597682280093376642077293432224055521871663873513775706666167956419195728705449217253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_591adcfef46a648e
  have hBridge7 : q11EdgeS004G030082P02AtanP6 = N3.frac (862635334492280315129423263366603381688692475211520906464790615361232632613727160325117144140029901162073701957528166291227217601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fda0ff385fb305d2
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-55545933551 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55545933550 rfl
  have hBridge11 : q11EdgeS004G030082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-55545933551 : Int) * (8939895701253006900438513221594694846196597682280093376642077293432224055521871663873513775706666167956419195728705449217253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-496574852574670068730702128167933858180958379942210676869036040851592246110161618068668003454285597033047066109847535905473140100755403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanH0) = N3.frac (-496574852574670068730702128167933858180958379942210676869036040851592246110161618068668003454285597033047066109847535905473140100755403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G030082P02AtanDown) = N3.frac (55545933551) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-55545933551) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (55545933551 : Int) * (862635334492280315129423263366603381688692475211520906464790615361232632613727160325117144140029901162073701957528166291227217601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (47915884968452860706644284551914923991852002396172854940140545841983427672614884297862880444692989929101643530297438149023385143107763631151 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G030082P02AtanDown) * q11EdgeS004G030082P02AtanP6) = N3.frac (47915884968452860706644284551914923991852002396172854940140545841983427672614884297862880444692989929101643530297438149023385143107763631151) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (47915884968452860706644284551914923991852002396172854940140545841983427672614884297862880444692989929101643530297438149023385143107763631151 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (47915884968452860706644284551914923991852002396172854940140545841983427672614884297862880444692989929101643530297438149023385143107763631151 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G030082P02AtanDown) * q11EdgeS004G030082P02AtanP6) / (13 : Rat)) = N3.frac (47915884968452860706644284551914923991852002396172854940140545841983427672614884297862880444692989929101643530297438149023385143107763631151) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-496574852574670068730702128167933858180958379942210676869036040851592246110161618068668003454285597033047066109847535905473140100755403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (47915884968452860706644284551914923991852002396172854940140545841983427672614884297862880444692989929101643530297438149023385143107763631151 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7804188088435006789095732355172357209146961594000052303176679623927186578038754742917758127725244623564679059406417607678887504522272163575540875842737185034279 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanH0) - (((-q11EdgeS004G030082P02AtanDown) * q11EdgeS004G030082P02AtanP6) / (13 : Rat))) = N3.frac (-7804188088435006789095732355172357209146961594000052303176679623927186578038754742917758127725244623564679059406417607678887504522272163575540875842737185034279) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-496574852574670068730702128167933858180958379942210676869036040851592246110161618068668003454285597033047066109847535905473140100755403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (47915884968452860706644284551914923991852002396172854940140545841983427672614884297862880444692989929101643530297438149023385143107763631151 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7804188088435006457038649523794032512102069649229629039642303018449301842864772057972604356504096439374917577683997399004497839561025790843481834105935221157849 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanH0) + (((-q11EdgeS004G030082P02AtanDown) * q11EdgeS004G030082P02AtanP6) / (13 : Rat))) = N3.frac (-7804188088435006457038649523794032512102069649229629039642303018449301842864772057972604356504096439374917577683997399004497839561025790843481834105935221157849) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-27772966775 : Int) * 1099511627776 - (-55545933551 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G030082P02AtanUp - q11EdgeS004G030082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-7804188088435006457038649523794032512102069649229629039642303018449301842864772057972604356504096439374917577683997399004497839561025790843481834105935221157849 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7804188088294387293589665653731448464886036472987183436305959392958851117618447187997468014145777250962422581843102994892134078232700336779008293294313380179929 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanH0) + (((-q11EdgeS004G030082P02AtanDown) * q11EdgeS004G030082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G030082P02AtanUp - q11EdgeS004G030082P02AtanDown)) = N3.frac (-7804188088294387293589665653731448464886036472987183436305959392958851117618447187997468014145777250962422581843102994892134078232700336779008293294313380179929) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G030082P02AtanSeries.lo = N3.frac (-7804188088435006789095732355172357209146961594000052303176679623927186578038754742917758127725244623564679059406417607678887504522272163575540875842737185034279) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a26efecc1e376052
  have hBridge53 : q11EdgeS004G030082P02AtanSeries.hi = N3.frac (-7804188088294387293589665653731448464886036472987183436305959392958851117618447187997468014145777250962422581843102994892134078232700336779008293294313380179929) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2760b3e5af37e676
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-7804188088435006789095732355172357209146961594000052303176679623927186578038754742917758127725244623564679059406417607678887504522272163575540875842737185034279 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-7804188088435006789095732355172357209146961594000052303176679623927186578038754742917758127725244623564679059406417607678887504522272163575540875842737185034279 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanH0) - (((-q11EdgeS004G030082P02AtanDown) * q11EdgeS004G030082P02AtanP6) / (13 : Rat))) = q11EdgeS004G030082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-7804188088294387293589665653731448464886036472987183436305959392958851117618447187997468014145777250962422581843102994892134078232700336779008293294313380179929 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-7804188088294387293589665653731448464886036472987183436305959392958851117618447187997468014145777250962422581843102994892134078232700336779008293294313380179929 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G030082P02AtanDown * q11EdgeS004G030082P02AtanH0) + (((-q11EdgeS004G030082P02AtanDown) * q11EdgeS004G030082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G030082P02AtanUp - q11EdgeS004G030082P02AtanDown)) = q11EdgeS004G030082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_9f947071e571acc8 : q11EdgeS004G030082P02AtanShifted.lo = N3.frac (8744150748777327970589610554361376226646476295422175511373383516535543706139543228546504070628628170059235613576156096964329464622116015495290744041317682653505011571680169609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a201891b405295e : q11EdgeS004G030082P02AtanShifted.hi = N3.frac (8744150748790738490729369532894281843556133295178052009176754096018176634654347530588492110592115898276950574348681142645446482602966850763470986820395920469802418583874482551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P02AtanShifted_exact : atanS q11EdgeS004G030082P02AtanReduced = q11EdgeS004G030082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G030082P02AtanReduced q11EdgeS004G030082P02AtanRatio q11EdgeS004G030082P02AtanIndex q11EdgeS004G030082P02AtanSeries q11EdgeS004G030082P02AtanShifted
    q11EdgeS004G030082P02AtanIndex_exact q11EdgeS004G030082P02AtanRatio_exact q11EdgeS004G030082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G030082P02AtanSeries.lo = N3.frac (-7804188088435006789095732355172357209146961594000052303176679623927186578038754742917758127725244623564679059406417607678887504522272163575540875842737185034279) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a26efecc1e376052
  have hBridge9 : q11EdgeS004G030082P02AtanSeries.hi = N3.frac (-7804188088294387293589665653731448464886036472987183436305959392958851117618447187997468014145777250962422581843102994892134078232700336779008293294313380179929) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2760b3e5af37e676
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-7804188088435006789095732355172357209146961594000052303176679623927186578038754742917758127725244623564679059406417607678887504522272163575540875842737185034279 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8744150748777327970589610554361376226646476295422175511373383516535543706139543228546504070628628170059235613576156096964329464622116015495290744041317682653505011571680169609 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G030082P02AtanSeries.lo) = N3.frac (8744150748777327970589610554361376226646476295422175511373383516535543706139543228546504070628628170059235613576156096964329464622116015495290744041317682653505011571680169609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-7804188088294387293589665653731448464886036472987183436305959392958851117618447187997468014145777250962422581843102994892134078232700336779008293294313380179929 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8744150748790738490729369532894281843556133295178052009176754096018176634654347530588492110592115898276950574348681142645446482602966850763470986820395920469802418583874482551 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G030082P02AtanSeries.hi) = N3.frac (8744150748790738490729369532894281843556133295178052009176754096018176634654347530588492110592115898276950574348681142645446482602966850763470986820395920469802418583874482551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G030082P02AtanShifted.lo = N3.frac (8744150748777327970589610554361376226646476295422175511373383516535543706139543228546504070628628170059235613576156096964329464622116015495290744041317682653505011571680169609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f947071e571acc8
  have hBridge21 : q11EdgeS004G030082P02AtanShifted.hi = N3.frac (8744150748790738490729369532894281843556133295178052009176754096018176634654347530588492110592115898276950574348681142645446482602966850763470986820395920469802418583874482551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a201891b405295e
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (8744150748777327970589610554361376226646476295422175511373383516535543706139543228546504070628628170059235613576156096964329464622116015495290744041317682653505011571680169609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8744150748777327970589610554361376226646476295422175511373383516535543706139543228546504070628628170059235613576156096964329464622116015495290744041317682653505011571680169609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G030082P02AtanSeries.lo) = q11EdgeS004G030082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (8744150748790738490729369532894281843556133295178052009176754096018176634654347530588492110592115898276950574348681142645446482602966850763470986820395920469802418583874482551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8744150748790738490729369532894281843556133295178052009176754096018176634654347530588492110592115898276950574348681142645446482602966850763470986820395920469802418583874482551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G030082P02AtanSeries.hi) = q11EdgeS004G030082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G030082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a251afeb07689c98 : q11EdgeS004G030082P02AtanPositive.lo = N3.frac (14417222229669758439243599094971116613373299518753874548711028230654440519530354122020113837107771453209726251649171951764782732856765244643632785158219023673682501148271529609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1af797f28f39250a : q11EdgeS004G030082P02AtanPositive.hi = N3.frac (14417222229683168959457083013470363085550328583456550648420198130619078374766295853900047050500783464089799663076107173825330596180879051611118123597851965255023499923097563511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P02AtanPositive_exact : atanP q11EdgeS004G030082P02AtanMagnitude = q11EdgeS004G030082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G030082P02AtanMagnitude q11EdgeS004G030082P02AtanReduced q11EdgeS004G030082P02AtanShifted q11EdgeS004G030082P02AtanPositive
    q11EdgeS004G030082P02AtanReduced_exact q11EdgeS004G030082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P02AtanMagnitude = N3.frac (8682855729287648601149) (5851776678550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt7 : (1 : Int) * 5851776678550000000000 < (8682855729287648601149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2831079050737648601148 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G030082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G030082P02AtanShifted.lo = N3.frac (8744150748777327970589610554361376226646476295422175511373383516535543706139543228546504070628628170059235613576156096964329464622116015495290744041317682653505011571680169609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f947071e571acc8
  have hBridge24 : q11EdgeS004G030082P02AtanShifted.hi = N3.frac (8744150748790738490729369532894281843556133295178052009176754096018176634654347530588492110592115898276950574348681142645446482602966850763470986820395920469802418583874482551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a201891b405295e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (8744150748790738490729369532894281843556133295178052009176754096018176634654347530588492110592115898276950574348681142645446482602966850763470986820395920469802418583874482551 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (14417222229669758439243599094971116613373299518753874548711028230654440519530354122020113837107771453209726251649171951764782732856765244643632785158219023673682501148271529609 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G030082P02AtanShifted.hi) = N3.frac (14417222229669758439243599094971116613373299518753874548711028230654440519530354122020113837107771453209726251649171951764782732856765244643632785158219023673682501148271529609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (8744150748777327970589610554361376226646476295422175511373383516535543706139543228546504070628628170059235613576156096964329464622116015495290744041317682653505011571680169609 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (14417222229683168959457083013470363085550328583456550648420198130619078374766295853900047050500783464089799663076107173825330596180879051611118123597851965255023499923097563511 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G030082P02AtanShifted.lo) = N3.frac (14417222229683168959457083013470363085550328583456550648420198130619078374766295853900047050500783464089799663076107173825330596180879051611118123597851965255023499923097563511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G030082P02AtanPositive.lo = N3.frac (14417222229669758439243599094971116613373299518753874548711028230654440519530354122020113837107771453209726251649171951764782732856765244643632785158219023673682501148271529609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a251afeb07689c98
  have hBridge46 : q11EdgeS004G030082P02AtanPositive.hi = N3.frac (14417222229683168959457083013470363085550328583456550648420198130619078374766295853900047050500783464089799663076107173825330596180879051611118123597851965255023499923097563511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1af797f28f39250a
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (14417222229669758439243599094971116613373299518753874548711028230654440519530354122020113837107771453209726251649171951764782732856765244643632785158219023673682501148271529609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (14417222229669758439243599094971116613373299518753874548711028230654440519530354122020113837107771453209726251649171951764782732856765244643632785158219023673682501148271529609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G030082P02AtanShifted.hi) = q11EdgeS004G030082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (14417222229683168959457083013470363085550328583456550648420198130619078374766295853900047050500783464089799663076107173825330596180879051611118123597851965255023499923097563511 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (14417222229683168959457083013470363085550328583456550648420198130619078374766295853900047050500783464089799663076107173825330596180879051611118123597851965255023499923097563511 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G030082P02AtanShifted.lo) = q11EdgeS004G030082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G030082P02AtanValue_exact : atanI q11EdgeS004G030082P02AtanArgument = q11EdgeS004G030082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G030082P02AtanArgument q11EdgeS004G030082P02AtanMagnitude q11EdgeS004G030082P02AtanPositive q11EdgeS004G030082P02AtanValue
    q11EdgeS004G030082P02AtanMagnitude_exact q11EdgeS004G030082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P02AtanArgument = N3.frac (8682855729287648601149) (5851776678550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt7 : (0 : Int) * 5851776678550000000000 ≤ (8682855729287648601149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8682855729287648601149 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G030082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082P02AtanPositive.lo = N3.frac (14417222229669758439243599094971116613373299518753874548711028230654440519530354122020113837107771453209726251649171951764782732856765244643632785158219023673682501148271529609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a251afeb07689c98
  have hBridge10 : q11EdgeS004G030082P02AtanPositive.hi = N3.frac (14417222229683168959457083013470363085550328583456550648420198130619078374766295853900047050500783464089799663076107173825330596180879051611118123597851965255023499923097563511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1af797f28f39250a
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1075070626642 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (14417222229669758439243599094971116613373299518753874548711028230654440519530354122020113837107771453209726251649171951764782732856765244643632785158219023673682501148271529609 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 949492441460375316178760621630419303705633235258635953347855687783022588599560318990442231117998369037941614011060927059653190805362503531178117762963025743018649228970819584 rfl
  have hInt13 : (14417222229669758439243599094971116613373299518753874548711028230654440519530354122020113837107771453209726251649171951764782732856765244643632785158219023673682501148271529609 : Int) * 1099511627776 < ((1075070626642 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13795495551807795737295652367729501077454230861142349390879630279806012097305296213481247899764036906848227454641533412801365941305578249477540234763381166256981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS004G030082P02AtanPositive.lo) = N3.frac (1075070626642) 1099511627776 := root129_rdn_cert (1075070626642 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1075070626644 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (14417222229683168959457083013470363085550328583456550648420198130619078374766295853900047050500783464089799663076107173825330596180879051611118123597851965255023499923097563511 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 949527357442858515809755285061220289447992993377927512982422769013726062288623834435752206504502013558677444059472621053776230190476523697539275287975905577612876039151681535 rfl
  have hInt17 : (14417222229683168959457083013470363085550328583456550648420198130619078374766295853900047050500783464089799663076107173825330596180879051611118123597851965255023499923097563511 : Int) * 1099511627776 ≤ (1075070626644 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13795460635825312537664657704298700091711871103023057831245063198575308623616232698035937924377533262327491624593121718807242901920464229311179077238368286422387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS004G030082P02AtanPositive.hi) = N3.frac (1075070626644) 1099511627776 := root129_rup_cert (1075070626644 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G030082P02AtanValue.lo = N3.frac (537535313321) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G030082P02AtanValue.hi = N3.frac (268767656661) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1075070626642 : Int) * 549755813888 = (537535313321 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G030082P02AtanPositive.lo) = q11EdgeS004G030082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1075070626644 : Int) * 274877906944 = (268767656661 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G030082P02AtanPositive.hi) = q11EdgeS004G030082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G030082P02 : EV := ⟨⟨((251386287983 : Rat) / 1099511627776), ((251386288853 : Rat) / 1099511627776)⟩, ⟨((1115085440431 : Rat) / 2199023255552), ((557542720845 : Rat) / 1099511627776)⟩, ⟨((537535313321 : Rat) / 549755813888), ((268767656661 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G030082P02AtU_exact : edge q11EdgeS004G030082P02U q11EdgeS004G030082Y = q11EdgeS004G030082P02 := by
  refine q11Edge082_exact q11EdgeS004G030082P02U q11EdgeS004G030082Y q11EdgeS004G030082P02LogArgument q11EdgeS004G030082P02AtanArgument q11EdgeS004G030082P02LogValue q11EdgeS004G030082P02AtanValue q11EdgeS004G030082P02
    q11EdgeS004G030082P02LogArgument_exact q11EdgeS004G030082P02AtanArgument_exact q11EdgeS004G030082P02LogValue_exact q11EdgeS004G030082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P02U = N3.frac (8682855729287648601149) (6305973962953478005000) := rfl
  have hBridge5 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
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
  have hInt17 : 0 < (6305973962953478005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6305973962953478004999 rfl
  have hInt18 : (0 : Int) * 6305973962953478005000 ≤ (8682855729287648601149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8682855729287648601149 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G030082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1261194792590695601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261194792590695600 rfl
  have hInt22 : (0 : Int) * 1261194792590695601 ≤ (1170355335710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1170355335710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G030082P02LogValue.lo = N3.frac (1115085440431) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G030082P02LogValue.hi = N3.frac (557542720845) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1115085440431 : Int) * (2199023255552 : Int) = (1115085440431 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P02LogValue.lo) = N3.frac (1115085440431) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (557542720845 : Int) * (1099511627776 : Int) = (557542720845 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P02LogValue.hi) = N3.frac (557542720845) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G030082P02AtanValue.lo = N3.frac (537535313321) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G030082P02AtanValue.hi = N3.frac (268767656661) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1115085440431 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1083937815121 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P02LogValue.lo) - (1 : Rat)) = N3.frac (-1083937815121) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8682855729287648601149 : Int) * (-1083937815121 : Int) * (13866983393440104243676326133760000 : Int) = (-9411675668214910874461059030174029 : Int) * 6305973962953478005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P02LogValue.lo) - (1 : Rat))) = N3.frac (-9411675668214910874461059030174029) (13866983393440104243676326133760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5416790388062540720186064896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1170355335710000000 : Int) * (537535313321 : Int) * (5416790388062540720186064896 : Int) = (4914900953732648359319609375 : Int) * 1261194792590695601 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G030082Y * q11EdgeS004G030082P02AtanValue.lo) = N3.frac (4914900953732648359319609375) (5416790388062540720186064896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5416790388062540720186064896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9411675668214910874461059030174029 : Int) * 5416790388062540720186064896 + (4914900953732648359319609375 : Int) * 13866983393440104243676326133760000) * (13866983393440104243676326133760000 : Int) = (3170470773340668925397140969825971 : Int) * 13866983393440104243676326133760000 * 5416790388062540720186064896 := rfl
  have hBridge57 : ((q11EdgeS004G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P02AtanValue.lo)) = N3.frac (3170470773340668925397140969825971) (13866983393440104243676326133760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((557542720845 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-541968906931 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P02LogValue.hi) - (1 : Rat)) = N3.frac (-541968906931) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6933491696720052121838163066880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8682855729287648601149 : Int) * (-541968906931 : Int) * (6933491696720052121838163066880000 : Int) = (-4705837828641597755643954720663719 : Int) * 6305973962953478005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P02LogValue.hi) - (1 : Rat))) = N3.frac (-4705837828641597755643954720663719) (6933491696720052121838163066880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2708395194031270360093032448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1170355335710000000 : Int) * (268767656661 : Int) * (2708395194031270360093032448 : Int) = (2457450476870895880189921875 : Int) * 1261194792590695601 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G030082Y * q11EdgeS004G030082P02AtanValue.hi) = N3.frac (2457450476870895880189921875) (2708395194031270360093032448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6933491696720052121838163066880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2708395194031270360093032448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6933491696720052121838163066880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4705837828641597755643954720663719 : Int) * 2708395194031270360093032448 + (2457450476870895880189921875 : Int) * 6933491696720052121838163066880000) * (6933491696720052121838163066880000 : Int) = (1585235392147895697642245279336281 : Int) * 6933491696720052121838163066880000 * 2708395194031270360093032448 := rfl
  have hBridge77 : ((q11EdgeS004G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P02AtanValue.hi)) = N3.frac (1585235392147895697642245279336281) (6933491696720052121838163066880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13866983393440104243676326133760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (251386287983 : Int) * 13866983393440104243676326133760000 ≤ (3170470773340668925397140969825971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13219797081753846889072335043690496 rfl
  have hInt80 : (3170470773340668925397140969825971 : Int) * 1099511627776 < ((251386287983 : Int)+1) * 13866983393440104243676326133760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 647186311686257354603991090069503 rfl
  have hBridge81 : (rdn ((q11EdgeS004G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P02AtanValue.lo))) = N3.frac (251386287983) 1099511627776 := root129_rdn_cert (251386287983 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6933491696720052121838163066880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((251386288853 : Int)-1) * 6933491696720052121838163066880000 < (1585235392147895697642245279336281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4047883766788274458712264782381055 rfl
  have hInt84 : (1585235392147895697642245279336281 : Int) * 1099511627776 ≤ (251386288853 : Int) * 6933491696720052121838163066880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2885607929931777663125898284498944 rfl
  have hBridge85 : (rup ((q11EdgeS004G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P02AtanValue.hi))) = N3.frac (251386288853) 1099511627776 := root129_rup_cert (251386288853 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G030082P02.g.lo = N3.frac (251386287983) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (251386287983 : Int) * 1099511627776 = (251386287983 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P02AtanValue.lo))) = q11EdgeS004G030082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G030082P02.g.hi = N3.frac (251386288853) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (251386288853 : Int) * 1099511627776 = (251386288853 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P02AtanValue.hi))) = q11EdgeS004G030082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G030082P02.l.lo = N3.frac (1115085440431) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1115085440431 : Int) * 2199023255552 = (1115085440431 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P02LogValue.lo) = q11EdgeS004G030082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G030082P02.l.hi = N3.frac (557542720845) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (557542720845 : Int) * 1099511627776 = (557542720845 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P02LogValue.hi) = q11EdgeS004G030082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G030082P02.a.lo = N3.frac (537535313321) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (537535313321 : Int) * 549755813888 = (537535313321 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G030082P02AtanValue.lo = q11EdgeS004G030082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G030082P02.a.hi = N3.frac (268767656661) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (268767656661 : Int) * 274877906944 = (268767656661 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G030082P02AtanValue.hi = q11EdgeS004G030082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G030082P02_exact : edge (q11EdgeS004G030082X - pinnedEdge 2) q11EdgeS004G030082Y = q11EdgeS004G030082P02 := by
  rw [q11EdgeS004G030082P02U_exact]
  exact q11EdgeS004G030082P02AtU_exact

end Li2Lean.P0.Q11Data
end
