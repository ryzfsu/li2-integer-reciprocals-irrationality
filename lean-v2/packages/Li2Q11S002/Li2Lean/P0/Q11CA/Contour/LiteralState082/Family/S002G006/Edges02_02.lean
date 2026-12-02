/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G006.Coordinates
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
def q11EdgeS002G006082P02U : Rat := ((2379412063475614356469 : Rat) / 1255518204436151405000)
def q11EdgeS002G006082P02LogArgument : Rat := ((5697774287667808022163475387173421002147961 : Rat) / 1576325961670577673545581288083474025000000)
def q11EdgeS002G006082P02AtanArgument : Rat := ((2379412063475614356469 : Rat) / 190190745975000000000)
theorem q11EdgeS002G006082P02U_exact : q11EdgeS002G006082X - pinnedEdge 2 = q11EdgeS002G006082P02U := by
  have hBridge1 : q11EdgeS002G006082X = N3.frac (3007171165693690058969) (1255518204436151405000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007171165693690058969 : Int) * 32 - (16 : Int) * 1255518204436151405000) * (1255518204436151405000 : Int) = (2379412063475614356469 : Int) * 1255518204436151405000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G006082X - pinnedEdge 2) = N3.frac (2379412063475614356469) (1255518204436151405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G006082P02U = N3.frac (2379412063475614356469) (1255518204436151405000) := rfl
  have hInt9 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2379412063475614356469 : Int) * 1255518204436151405000 = (2379412063475614356469 : Int) * 1255518204436151405000 := rfl
  have hBridge12 : (q11EdgeS002G006082X - pinnedEdge 2) = q11EdgeS002G006082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G006082P02LogArgument_exact : q11EdgeS002G006082P02U ^ 2 + q11EdgeS002G006082Y ^ 2 = q11EdgeS002G006082P02LogArgument := by
  have hBridge1 : q11EdgeS002G006082P02U = N3.frac (2379412063475614356469) (1255518204436151405000) := rfl
  have hInt2 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2379412063475614356469 : Int) * (2379412063475614356469 : Int) * (1576325961670577673545581288083474025000000 : Int) = (5661601767813281043462850387173421002147961 : Int) * 1255518204436151405000 * 1255518204436151405000 := rfl
  have hBridge6 : (q11EdgeS002G006082P02U * q11EdgeS002G006082P02U) = N3.frac (5661601767813281043462850387173421002147961) (1576325961670577673545581288083474025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P02U ^ 2) = (q11EdgeS002G006082P02U * q11EdgeS002G006082P02U) := pow_two q11EdgeS002G006082P02U
  have hBridge8 : (q11EdgeS002G006082P02U ^ 2) = N3.frac (5661601767813281043462850387173421002147961) (1576325961670577673545581288083474025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082Y = N3.frac (38038149195000000) (251103640887230281) := rfl
  have hInt10 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63053038466823106941823251523338961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38038149195000000 : Int) * (38038149195000000 : Int) * (63053038466823106941823251523338961 : Int) = (1446900794181079148025000000000000 : Int) * 251103640887230281 * 251103640887230281 := rfl
  have hBridge14 : (q11EdgeS002G006082Y * q11EdgeS002G006082Y) = N3.frac (1446900794181079148025000000000000) (63053038466823106941823251523338961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G006082Y ^ 2) = (q11EdgeS002G006082Y * q11EdgeS002G006082Y) := pow_two q11EdgeS002G006082Y
  have hBridge16 : (q11EdgeS002G006082Y ^ 2) = N3.frac (1446900794181079148025000000000000) (63053038466823106941823251523338961) := hBridge15.trans hBridge14
  have hInt17 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63053038466823106941823251523338961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((5661601767813281043462850387173421002147961 : Int) * 63053038466823106941823251523338961 + (1446900794181079148025000000000000 : Int) * 1576325961670577673545581288083474025000000) * (1576325961670577673545581288083474025000000 : Int) = (5697774287667808022163475387173421002147961 : Int) * 1576325961670577673545581288083474025000000 * 63053038466823106941823251523338961 := rfl
  have hBridge21 : ((q11EdgeS002G006082P02U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = N3.frac (5697774287667808022163475387173421002147961) (1576325961670577673545581288083474025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G006082P02LogArgument = N3.frac (5697774287667808022163475387173421002147961) (1576325961670577673545581288083474025000000) := rfl
  have hInt23 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5697774287667808022163475387173421002147961 : Int) * 1576325961670577673545581288083474025000000 = (5697774287667808022163475387173421002147961 : Int) * 1576325961670577673545581288083474025000000 := rfl
  have hBridge26 : ((q11EdgeS002G006082P02U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = q11EdgeS002G006082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G006082P02AtanArgument_exact : q11EdgeS002G006082P02U / q11EdgeS002G006082Y = q11EdgeS002G006082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G006082P02U = N3.frac (2379412063475614356469) (1255518204436151405000) := rfl
  have hBridge2 : q11EdgeS002G006082Y = N3.frac (38038149195000000) (251103640887230281) := rfl
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38038149195000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2379412063475614356469 : Int) * 251103640887230281 * (190190745975000000000 : Int) = (2379412063475614356469 : Int) * 1255518204436151405000 * (38038149195000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G006082P02U / q11EdgeS002G006082Y) = N3.frac (2379412063475614356469) (190190745975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G006082P02AtanArgument = N3.frac (2379412063475614356469) (190190745975000000000) := rfl
  have hInt10 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2379412063475614356469 : Int) * 190190745975000000000 = (2379412063475614356469 : Int) * 190190745975000000000 := rfl
  have hBridge13 : (q11EdgeS002G006082P02U / q11EdgeS002G006082Y) = q11EdgeS002G006082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G006082P02LogK : Int := 2
def q11EdgeS002G006082P02LogDown : Rat := ((993571322503 : Rat) / 1099511627776)
def q11EdgeS002G006082P02LogUp : Rat := ((124196415313 : Rat) / 137438953472)
def q11EdgeS002G006082P02LogY : Rat := ((-105940305273 : Rat) / 2093082950279)
theorem q11EdgeS002G006082P02LogK_exact : logRed q11EdgeS002G006082P02LogArgument = q11EdgeS002G006082P02LogK := by
  have hBridge1 : q11EdgeS002G006082P02LogArgument = N3.frac (5697774287667808022163475387173421002147961) (1576325961670577673545581288083474025000000) := rfl
  have hInt2 : (1576325961670577673545581288083474025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-143198851877859822694165633555356547362359 : Int) * 5697774287667808022163475387173421002147961 + (517605340578493536138580157273644389299520 : Int) * 1576325961670577673545581288083474025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G006082P02LogArgument.num = (5697774287667808022163475387173421002147961 : Int) ∧ q11EdgeS002G006082P02LogArgument.den = (1576325961670577673545581288083474025000000 : Nat) := N3.canonical hInt2 (-143198851877859822694165633555356547362359) (517605340578493536138580157273644389299520) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5697774287667808022163475387173421002147961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5697774287667808022163475387173421002147961 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5697774287667808022163475387173421002147961 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1576325961670577673545581288083474025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1576325961670577673545581288083474025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1576325961670577673545581288083474025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6305303846682310694182325152333896100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5697774287667808022163475387173421002147961 : Int) * 1 * (6305303846682310694182325152333896100000000 : Int) = (5697774287667808022163475387173421002147961 : Int) * 1576325961670577673545581288083474025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G006082P02LogArgument / pow2z (2 : Int)) = N3.frac (5697774287667808022163475387173421002147961) (6305303846682310694182325152333896100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6305303846682310694182325152333896100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6305303846682310694182325152333896099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5697774287667808022163475387173421002147961 : Int) * 3 ≤ (4 : Int) * 6305303846682310694182325152333896100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8127892523725818710238874447815321393556117 rfl
  have hBridge42 : (q11EdgeS002G006082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6305303846682310694182325152333896100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6305303846682310694182325152333896099999999 rfl
  have hInt45 : (2 : Int) * 6305303846682310694182325152333896100000000 ≤ (5697774287667808022163475387173421002147961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4482715169638802678125775856852470806443883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G006082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G006082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G006082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5697774287667808022163475387173421002147961 : Int) - (Nat.log2 1576325961670577673545581288083474025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G006082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G006082P02LogDown_exact : rdn (q11EdgeS002G006082P02LogArgument / pow2z q11EdgeS002G006082P02LogK) = q11EdgeS002G006082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G006082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G006082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G006082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P02LogArgument = N3.frac (5697774287667808022163475387173421002147961) (1576325961670577673545581288083474025000000) := rfl
  have hInt10 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6305303846682310694182325152333896100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5697774287667808022163475387173421002147961 : Int) * 1 * (6305303846682310694182325152333896100000000 : Int) = (5697774287667808022163475387173421002147961 : Int) * 1576325961670577673545581288083474025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P02LogArgument / pow2z q11EdgeS002G006082P02LogK) = N3.frac (5697774287667808022163475387173421002147961) (6305303846682310694182325152333896100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6305303846682310694182325152333896100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (993571322503 : Int) * 6305303846682310694182325152333896100000000 ≤ (5697774287667808022163475387173421002147961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2473895888161118312409872562655853209364736 rfl
  have hInt18 : (5697774287667808022163475387173421002147961 : Int) * 1099511627776 < ((993571322503 : Int)+1) * 6305303846682310694182325152333896100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3831407958521192381772452589678042890635263 rfl
  have hBridge19 : (rdn (q11EdgeS002G006082P02LogArgument / pow2z q11EdgeS002G006082P02LogK)) = N3.frac (993571322503) 1099511627776 := root129_rdn_cert (993571322503 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G006082P02LogDown = N3.frac (993571322503) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (993571322503 : Int) * 1099511627776 = (993571322503 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G006082P02LogArgument / pow2z q11EdgeS002G006082P02LogK)) = q11EdgeS002G006082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G006082P02LogUp_exact : rup (q11EdgeS002G006082P02LogArgument / pow2z q11EdgeS002G006082P02LogK) = q11EdgeS002G006082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G006082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G006082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G006082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P02LogArgument = N3.frac (5697774287667808022163475387173421002147961) (1576325961670577673545581288083474025000000) := rfl
  have hInt10 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6305303846682310694182325152333896100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5697774287667808022163475387173421002147961 : Int) * 1 * (6305303846682310694182325152333896100000000 : Int) = (5697774287667808022163475387173421002147961 : Int) * 1576325961670577673545581288083474025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P02LogArgument / pow2z q11EdgeS002G006082P02LogK) = N3.frac (5697774287667808022163475387173421002147961) (6305303846682310694182325152333896100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6305303846682310694182325152333896100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((993571322504 : Int)-1) * 6305303846682310694182325152333896100000000 < (5697774287667808022163475387173421002147961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2473895888161118312409872562655853209364735 rfl
  have hInt18 : (5697774287667808022163475387173421002147961 : Int) * 1099511627776 ≤ (993571322504 : Int) * 6305303846682310694182325152333896100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3831407958521192381772452589678042890635264 rfl
  have hBridge19 : (rup (q11EdgeS002G006082P02LogArgument / pow2z q11EdgeS002G006082P02LogK)) = N3.frac (993571322504) 1099511627776 := root129_rup_cert (993571322504 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G006082P02LogUp = N3.frac (124196415313) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (993571322504 : Int) * 137438953472 = (124196415313 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G006082P02LogArgument / pow2z q11EdgeS002G006082P02LogK)) = q11EdgeS002G006082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G006082P02LogY_exact : logCoordinate q11EdgeS002G006082P02LogDown = q11EdgeS002G006082P02LogY := by
  have hBridge1 : q11EdgeS002G006082P02LogDown = N3.frac (993571322503) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((993571322503 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-105940305273 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G006082P02LogDown - (1 : Rat)) = N3.frac (-105940305273) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((993571322503 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2093082950279 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G006082P02LogDown + (1 : Rat)) = N3.frac (2093082950279) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-105940305273 : Int) * 1099511627776 * (2093082950279 : Int) = (-105940305273 : Int) * 1099511627776 * (2093082950279 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G006082P02LogDown - (1 : Rat)) / (q11EdgeS002G006082P02LogDown + (1 : Rat))) = N3.frac (-105940305273) (2093082950279) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G006082P02LogDown = ((q11EdgeS002G006082P02LogDown - (1 : Rat)) / (q11EdgeS002G006082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G006082P02LogDown = N3.frac (-105940305273) (2093082950279) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G006082P02LogY = N3.frac (-105940305273) (2093082950279) := rfl
  have hInt23 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-105940305273 : Int) * 2093082950279 = (-105940305273 : Int) * 2093082950279 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G006082P02LogDown = q11EdgeS002G006082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G006082P02LogH0 : Rat := ((56533219607792318207055066256048274616437670478273367265360355453949175777356332666603301858925582890289416136022800458325092 : Rat) / 56484910500542741086730631989298319764326488108523119026613805566079853892926156370182970964913805339519205660670743332482035)
def q11EdgeS002G006082P02LogH1 : Rat := ((12913020082405746462788918166067069268265639154443836092332203817030281515030775806957274009928975299 : Rat) / 38679497160990278636165037507736496743810233763001564264019309721821944268056966597570817502946500905)
def q11EdgeS002G006082P02LogH2 : Rat := ((589674357953406447622395272322972009725227914065118639096168715807764458272 : Rat) / 2942975757929150457195635131924707464172697309896522256523922013358911201235)
def q11EdgeS002G006082P02LogH3 : Rat := ((19231451087925226322816411319094017728925005046245 : Rat) / 134351896184840391072874701615563507916091755948967)
def q11EdgeS002G006082P02LogH4 : Rat := ((4390178976251554412036092 : Rat) / 39428966130737785075600569)
def q11EdgeS002G006082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082P02LogP1 : Rat := ((11223348281336431604529 : Rat) / 4380996236748642786177841)
def q11EdgeS002G006082P02LogP2 : Rat := ((125963546644177433101842434153823957453311841 : Rat) / 19193128026405770153267814516509072559441679421281)
def q11EdgeS002G006082P02LogP3 : Rat := ((1413732754739970230572219928547001210048754612851313652272624927889 : Rat) / 84085021655118584491303860912134498976362780282757778757826343238826034321)
def q11EdgeS002G006082P02LogP4 : Rat := ((15866815083179863868336269596253034898880147359023618660545554383520279480641299190809281 : Rat) / 368376163438002653677762261978442826131526035838110135847802949731637564457685396167341119075680961)
def q11EdgeS002G006082P02LogP5 : Rat := ((178078791794089695217705021903787227251373238224240501573493748165249510085440655111858701990863076736854833649 : Rat) / 1613854585729792602478018056837094850409328231672089115046108730459424396940747324862370598997537295414834447447735523785201)
def q11EdgeS002G006082P02LogP6 : Rat := ((1998640301824664820437314893089974802849568415239428578819880640281458243865107682194869193185335919087268098185166832562482449996321 : Rat) / 7070290866741761298063478670245452592864372288446616912312664890166666192462965508464840260628627901280863750506256853046366938389710875495469931041)
theorem q11EdgeS002G006082P02LogH6_exact : hsum (q11EdgeS002G006082P02LogY ^ 2) 6 0 = q11EdgeS002G006082P02LogH6 := by
  have hBridge1 : q11EdgeS002G006082P02LogY = N3.frac (-105940305273) (2093082950279) := rfl
  have hInt2 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105940305273 : Int) * (-105940305273 : Int) * (4380996236748642786177841 : Int) = (11223348281336431604529 : Int) * 2093082950279 * 2093082950279 := rfl
  have hBridge6 : (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogY) = N3.frac (11223348281336431604529) (4380996236748642786177841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P02LogY ^ 2) = (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogY) := pow_two q11EdgeS002G006082P02LogY
  have hBridge8 : (q11EdgeS002G006082P02LogY ^ 2) = N3.frac (11223348281336431604529) (4380996236748642786177841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G006082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G006082P02LogH5_exact : hsum (q11EdgeS002G006082P02LogY ^ 2) 5 1 = q11EdgeS002G006082P02LogH5 := by
  have hBridge1 : q11EdgeS002G006082P02LogY = N3.frac (-105940305273) (2093082950279) := rfl
  have hInt2 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105940305273 : Int) * (-105940305273 : Int) * (4380996236748642786177841 : Int) = (11223348281336431604529 : Int) * 2093082950279 * 2093082950279 := rfl
  have hBridge6 : (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogY) = N3.frac (11223348281336431604529) (4380996236748642786177841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P02LogY ^ 2) = (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogY) := pow_two q11EdgeS002G006082P02LogY
  have hBridge8 : (q11EdgeS002G006082P02LogY ^ 2) = N3.frac (11223348281336431604529) (4380996236748642786177841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11223348281336431604529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4380996236748642786177841 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G006082P02LogY ^ 2) * q11EdgeS002G006082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082P02LogY ^ 2) * q11EdgeS002G006082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082P02LogY ^ 2) * q11EdgeS002G006082P02LogH6)) = q11EdgeS002G006082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P02LogY ^ 2) 5 0 q11EdgeS002G006082P02LogH6 q11EdgeS002G006082P02LogH5 q11EdgeS002G006082P02LogH6_exact hBridge32
theorem q11EdgeS002G006082P02LogH4_exact : hsum (q11EdgeS002G006082P02LogY ^ 2) 4 2 = q11EdgeS002G006082P02LogH4 := by
  have hBridge1 : q11EdgeS002G006082P02LogY = N3.frac (-105940305273) (2093082950279) := rfl
  have hInt2 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105940305273 : Int) * (-105940305273 : Int) * (4380996236748642786177841 : Int) = (11223348281336431604529 : Int) * 2093082950279 * 2093082950279 := rfl
  have hBridge6 : (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogY) = N3.frac (11223348281336431604529) (4380996236748642786177841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P02LogY ^ 2) = (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogY) := pow_two q11EdgeS002G006082P02LogY
  have hBridge8 : (q11EdgeS002G006082P02LogY ^ 2) = N3.frac (11223348281336431604529) (4380996236748642786177841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P02LogH4 = N3.frac (4390178976251554412036092) (39428966130737785075600569) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11223348281336431604529 : Int) * (1 : Int) * (4380996236748642786177841 : Int) = (1020304389212402873139 : Int) * 4380996236748642786177841 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G006082P02LogY ^ 2) * q11EdgeS002G006082P02LogH5) = N3.frac (1020304389212402873139) (4380996236748642786177841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39428966130737785075600569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4380996236748642786177841 + (1020304389212402873139 : Int) * 9) * (39428966130737785075600569 : Int) = (4390178976251554412036092 : Int) * 9 * 4380996236748642786177841 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082P02LogY ^ 2) * q11EdgeS002G006082P02LogH5)) = N3.frac (4390178976251554412036092) (39428966130737785075600569) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39428966130737785075600569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39428966130737785075600569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4390178976251554412036092 : Int) * 39428966130737785075600569 = (4390178976251554412036092 : Int) * 39428966130737785075600569 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082P02LogY ^ 2) * q11EdgeS002G006082P02LogH5)) = q11EdgeS002G006082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P02LogY ^ 2) 4 1 q11EdgeS002G006082P02LogH5 q11EdgeS002G006082P02LogH4 q11EdgeS002G006082P02LogH5_exact hBridge32
theorem q11EdgeS002G006082P02LogH3_exact : hsum (q11EdgeS002G006082P02LogY ^ 2) 3 3 = q11EdgeS002G006082P02LogH3 := by
  have hBridge1 : q11EdgeS002G006082P02LogY = N3.frac (-105940305273) (2093082950279) := rfl
  have hInt2 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105940305273 : Int) * (-105940305273 : Int) * (4380996236748642786177841 : Int) = (11223348281336431604529 : Int) * 2093082950279 * 2093082950279 := rfl
  have hBridge6 : (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogY) = N3.frac (11223348281336431604529) (4380996236748642786177841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P02LogY ^ 2) = (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogY) := pow_two q11EdgeS002G006082P02LogY
  have hBridge8 : (q11EdgeS002G006082P02LogY ^ 2) = N3.frac (11223348281336431604529) (4380996236748642786177841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P02LogH3 = N3.frac (19231451087925226322816411319094017728925005046245) (134351896184840391072874701615563507916091755948967) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P02LogH4 = N3.frac (4390178976251554412036092) (39428966130737785075600569) := rfl
  have hInt19 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39428966130737785075600569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19193128026405770153267814516509072559441679421281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11223348281336431604529 : Int) * (4390178976251554412036092 : Int) * (19193128026405770153267814516509072559441679421281 : Int) = (5474723074208024221228114654992167069046517852 : Int) * 4380996236748642786177841 * 39428966130737785075600569 := rfl
  have hBridge23 : ((q11EdgeS002G006082P02LogY ^ 2) * q11EdgeS002G006082P02LogH4) = N3.frac (5474723074208024221228114654992167069046517852) (19193128026405770153267814516509072559441679421281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19193128026405770153267814516509072559441679421281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (134351896184840391072874701615563507916091755948967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19193128026405770153267814516509072559441679421281 + (5474723074208024221228114654992167069046517852 : Int) * 7) * (134351896184840391072874701615563507916091755948967 : Int) = (19231451087925226322816411319094017728925005046245 : Int) * 7 * 19193128026405770153267814516509072559441679421281 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082P02LogY ^ 2) * q11EdgeS002G006082P02LogH4)) = N3.frac (19231451087925226322816411319094017728925005046245) (134351896184840391072874701615563507916091755948967) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (134351896184840391072874701615563507916091755948967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (134351896184840391072874701615563507916091755948967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19231451087925226322816411319094017728925005046245 : Int) * 134351896184840391072874701615563507916091755948967 = (19231451087925226322816411319094017728925005046245 : Int) * 134351896184840391072874701615563507916091755948967 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082P02LogY ^ 2) * q11EdgeS002G006082P02LogH4)) = q11EdgeS002G006082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P02LogY ^ 2) 3 2 q11EdgeS002G006082P02LogH4 q11EdgeS002G006082P02LogH3 q11EdgeS002G006082P02LogH4_exact hBridge32
theorem q11EdgeS002G006082P02LogH2_exact : hsum (q11EdgeS002G006082P02LogY ^ 2) 2 4 = q11EdgeS002G006082P02LogH2 := by
  have hBridge1 : q11EdgeS002G006082P02LogY = N3.frac (-105940305273) (2093082950279) := rfl
  have hInt2 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105940305273 : Int) * (-105940305273 : Int) * (4380996236748642786177841 : Int) = (11223348281336431604529 : Int) * 2093082950279 * 2093082950279 := rfl
  have hBridge6 : (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogY) = N3.frac (11223348281336431604529) (4380996236748642786177841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P02LogY ^ 2) = (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogY) := pow_two q11EdgeS002G006082P02LogY
  have hBridge8 : (q11EdgeS002G006082P02LogY ^ 2) = N3.frac (11223348281336431604529) (4380996236748642786177841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P02LogH2 = N3.frac (589674357953406447622395272322972009725227914065118639096168715807764458272) (2942975757929150457195635131924707464172697309896522256523922013358911201235) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P02LogH3 = N3.frac (19231451087925226322816411319094017728925005046245) (134351896184840391072874701615563507916091755948967) := rfl
  have hInt19 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (134351896184840391072874701615563507916091755948967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (588595151585830091439127026384941492834539461979304451304784402671782240247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11223348281336431604529 : Int) * (19231451087925226322816411319094017728925005046245 : Int) * (588595151585830091439127026384941492834539461979304451304784402671782240247 : Int) = (215841273515271236653649187606103378137690417162837558276862627196443605 : Int) * 4380996236748642786177841 * 134351896184840391072874701615563507916091755948967 := rfl
  have hBridge23 : ((q11EdgeS002G006082P02LogY ^ 2) * q11EdgeS002G006082P02LogH3) = N3.frac (215841273515271236653649187606103378137690417162837558276862627196443605) (588595151585830091439127026384941492834539461979304451304784402671782240247) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (588595151585830091439127026384941492834539461979304451304784402671782240247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2942975757929150457195635131924707464172697309896522256523922013358911201235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 588595151585830091439127026384941492834539461979304451304784402671782240247 + (215841273515271236653649187606103378137690417162837558276862627196443605 : Int) * 5) * (2942975757929150457195635131924707464172697309896522256523922013358911201235 : Int) = (589674357953406447622395272322972009725227914065118639096168715807764458272 : Int) * 5 * 588595151585830091439127026384941492834539461979304451304784402671782240247 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082P02LogY ^ 2) * q11EdgeS002G006082P02LogH3)) = N3.frac (589674357953406447622395272322972009725227914065118639096168715807764458272) (2942975757929150457195635131924707464172697309896522256523922013358911201235) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2942975757929150457195635131924707464172697309896522256523922013358911201235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2942975757929150457195635131924707464172697309896522256523922013358911201235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (589674357953406447622395272322972009725227914065118639096168715807764458272 : Int) * 2942975757929150457195635131924707464172697309896522256523922013358911201235 = (589674357953406447622395272322972009725227914065118639096168715807764458272 : Int) * 2942975757929150457195635131924707464172697309896522256523922013358911201235 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082P02LogY ^ 2) * q11EdgeS002G006082P02LogH3)) = q11EdgeS002G006082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P02LogY ^ 2) 2 3 q11EdgeS002G006082P02LogH3 q11EdgeS002G006082P02LogH2 q11EdgeS002G006082P02LogH3_exact hBridge32
theorem q11EdgeS002G006082P02LogH1_exact : hsum (q11EdgeS002G006082P02LogY ^ 2) 1 5 = q11EdgeS002G006082P02LogH1 := by
  have hBridge1 : q11EdgeS002G006082P02LogY = N3.frac (-105940305273) (2093082950279) := rfl
  have hInt2 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105940305273 : Int) * (-105940305273 : Int) * (4380996236748642786177841 : Int) = (11223348281336431604529 : Int) * 2093082950279 * 2093082950279 := rfl
  have hBridge6 : (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogY) = N3.frac (11223348281336431604529) (4380996236748642786177841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P02LogY ^ 2) = (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogY) := pow_two q11EdgeS002G006082P02LogY
  have hBridge8 : (q11EdgeS002G006082P02LogY ^ 2) = N3.frac (11223348281336431604529) (4380996236748642786177841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P02LogH1 = N3.frac (12913020082405746462788918166067069268265639154443836092332203817030281515030775806957274009928975299) (38679497160990278636165037507736496743810233763001564264019309721821944268056966597570817502946500905) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P02LogH2 = N3.frac (589674357953406447622395272322972009725227914065118639096168715807764458272) (2942975757929150457195635131924707464172697309896522256523922013358911201235) := rfl
  have hInt19 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2942975757929150457195635131924707464172697309896522256523922013358911201235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12893165720330092878721679169245498914603411254333854754673103240607314756018988865856939167648833635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11223348281336431604529 : Int) * (589674357953406447622395272322972009725227914065118639096168715807764458272 : Int) * (12893165720330092878721679169245498914603411254333854754673103240607314756018988865856939167648833635 : Int) = (6618120691884528022412998940523451220742633369993779219700192140988919670595647033444947426713888 : Int) * 4380996236748642786177841 * 2942975757929150457195635131924707464172697309896522256523922013358911201235 := rfl
  have hBridge23 : ((q11EdgeS002G006082P02LogY ^ 2) * q11EdgeS002G006082P02LogH2) = N3.frac (6618120691884528022412998940523451220742633369993779219700192140988919670595647033444947426713888) (12893165720330092878721679169245498914603411254333854754673103240607314756018988865856939167648833635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12893165720330092878721679169245498914603411254333854754673103240607314756018988865856939167648833635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38679497160990278636165037507736496743810233763001564264019309721821944268056966597570817502946500905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12893165720330092878721679169245498914603411254333854754673103240607314756018988865856939167648833635 + (6618120691884528022412998940523451220742633369993779219700192140988919670595647033444947426713888 : Int) * 3) * (38679497160990278636165037507736496743810233763001564264019309721821944268056966597570817502946500905 : Int) = (12913020082405746462788918166067069268265639154443836092332203817030281515030775806957274009928975299 : Int) * 3 * 12893165720330092878721679169245498914603411254333854754673103240607314756018988865856939167648833635 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082P02LogY ^ 2) * q11EdgeS002G006082P02LogH2)) = N3.frac (12913020082405746462788918166067069268265639154443836092332203817030281515030775806957274009928975299) (38679497160990278636165037507736496743810233763001564264019309721821944268056966597570817502946500905) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38679497160990278636165037507736496743810233763001564264019309721821944268056966597570817502946500905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38679497160990278636165037507736496743810233763001564264019309721821944268056966597570817502946500905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12913020082405746462788918166067069268265639154443836092332203817030281515030775806957274009928975299 : Int) * 38679497160990278636165037507736496743810233763001564264019309721821944268056966597570817502946500905 = (12913020082405746462788918166067069268265639154443836092332203817030281515030775806957274009928975299 : Int) * 38679497160990278636165037507736496743810233763001564264019309721821944268056966597570817502946500905 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082P02LogY ^ 2) * q11EdgeS002G006082P02LogH2)) = q11EdgeS002G006082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P02LogY ^ 2) 1 4 q11EdgeS002G006082P02LogH2 q11EdgeS002G006082P02LogH1 q11EdgeS002G006082P02LogH2_exact hBridge32
theorem q11EdgeS002G006082P02LogH0_exact : hsum (q11EdgeS002G006082P02LogY ^ 2) 0 6 = q11EdgeS002G006082P02LogH0 := by
  have hBridge1 : q11EdgeS002G006082P02LogY = N3.frac (-105940305273) (2093082950279) := rfl
  have hInt2 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105940305273 : Int) * (-105940305273 : Int) * (4380996236748642786177841 : Int) = (11223348281336431604529 : Int) * 2093082950279 * 2093082950279 := rfl
  have hBridge6 : (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogY) = N3.frac (11223348281336431604529) (4380996236748642786177841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P02LogY ^ 2) = (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogY) := pow_two q11EdgeS002G006082P02LogY
  have hBridge8 : (q11EdgeS002G006082P02LogY ^ 2) = N3.frac (11223348281336431604529) (4380996236748642786177841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P02LogH0 = N3.frac (56533219607792318207055066256048274616437670478273367265360355453949175777356332666603301858925582890289416136022800458325092) (56484910500542741086730631989298319764326488108523119026613805566079853892926156370182970964913805339519205660670743332482035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P02LogH1 = N3.frac (12913020082405746462788918166067069268265639154443836092332203817030281515030775806957274009928975299) (38679497160990278636165037507736496743810233763001564264019309721821944268056966597570817502946500905) := rfl
  have hInt19 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38679497160990278636165037507736496743810233763001564264019309721821944268056966597570817502946500905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56484910500542741086730631989298319764326488108523119026613805566079853892926156370182970964913805339519205660670743332482035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11223348281336431604529 : Int) * (12913020082405746462788918166067069268265639154443836092332203817030281515030775806957274009928975299 : Int) * (56484910500542741086730631989298319764326488108523119026613805566079853892926156370182970964913805339519205660670743332482035 : Int) = (48309107249577120324434266749954852111182369750248238746549887869321884430176296420330894011777550770210475352057125843057 : Int) * 4380996236748642786177841 * 38679497160990278636165037507736496743810233763001564264019309721821944268056966597570817502946500905 := rfl
  have hBridge23 : ((q11EdgeS002G006082P02LogY ^ 2) * q11EdgeS002G006082P02LogH1) = N3.frac (48309107249577120324434266749954852111182369750248238746549887869321884430176296420330894011777550770210475352057125843057) (56484910500542741086730631989298319764326488108523119026613805566079853892926156370182970964913805339519205660670743332482035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56484910500542741086730631989298319764326488108523119026613805566079853892926156370182970964913805339519205660670743332482035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56484910500542741086730631989298319764326488108523119026613805566079853892926156370182970964913805339519205660670743332482035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56484910500542741086730631989298319764326488108523119026613805566079853892926156370182970964913805339519205660670743332482035 + (48309107249577120324434266749954852111182369750248238746549887869321884430176296420330894011777550770210475352057125843057 : Int) * 1) * (56484910500542741086730631989298319764326488108523119026613805566079853892926156370182970964913805339519205660670743332482035 : Int) = (56533219607792318207055066256048274616437670478273367265360355453949175777356332666603301858925582890289416136022800458325092 : Int) * 1 * 56484910500542741086730631989298319764326488108523119026613805566079853892926156370182970964913805339519205660670743332482035 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082P02LogY ^ 2) * q11EdgeS002G006082P02LogH1)) = N3.frac (56533219607792318207055066256048274616437670478273367265360355453949175777356332666603301858925582890289416136022800458325092) (56484910500542741086730631989298319764326488108523119026613805566079853892926156370182970964913805339519205660670743332482035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56484910500542741086730631989298319764326488108523119026613805566079853892926156370182970964913805339519205660670743332482035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56484910500542741086730631989298319764326488108523119026613805566079853892926156370182970964913805339519205660670743332482035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56533219607792318207055066256048274616437670478273367265360355453949175777356332666603301858925582890289416136022800458325092 : Int) * 56484910500542741086730631989298319764326488108523119026613805566079853892926156370182970964913805339519205660670743332482035 = (56533219607792318207055066256048274616437670478273367265360355453949175777356332666603301858925582890289416136022800458325092 : Int) * 56484910500542741086730631989298319764326488108523119026613805566079853892926156370182970964913805339519205660670743332482035 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082P02LogY ^ 2) * q11EdgeS002G006082P02LogH1)) = q11EdgeS002G006082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P02LogY ^ 2) 0 5 q11EdgeS002G006082P02LogH1 q11EdgeS002G006082P02LogH0 q11EdgeS002G006082P02LogH1_exact hBridge32
theorem q11EdgeS002G006082P02LogP0_exact : (q11EdgeS002G006082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G006082P02LogP0 := by
  have hBridge1 : q11EdgeS002G006082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G006082P02LogP1_exact : (q11EdgeS002G006082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G006082P02LogP1 := by
  have hBridge1 : q11EdgeS002G006082P02LogP1 = N3.frac (11223348281336431604529) (4380996236748642786177841) := rfl
  have hBridge2 : q11EdgeS002G006082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082P02LogY = N3.frac (-105940305273) (2093082950279) := rfl
  have hInt4 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105940305273 : Int) * (-105940305273 : Int) * (4380996236748642786177841 : Int) = (11223348281336431604529 : Int) * 2093082950279 * 2093082950279 := rfl
  have hBridge8 : (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogY) = N3.frac (11223348281336431604529) (4380996236748642786177841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P02LogY ^ 2) = (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogY) := pow_two q11EdgeS002G006082P02LogY
  have hBridge10 : (q11EdgeS002G006082P02LogY ^ 2) = N3.frac (11223348281336431604529) (4380996236748642786177841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11223348281336431604529 : Int) * (4380996236748642786177841 : Int) = (11223348281336431604529 : Int) * 1 * 4380996236748642786177841 := rfl
  have hBridge15 : (q11EdgeS002G006082P02LogP0 * (q11EdgeS002G006082P02LogY ^ 2)) = N3.frac (11223348281336431604529) (4380996236748642786177841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11223348281336431604529 : Int) * 4380996236748642786177841 = (11223348281336431604529 : Int) * 4380996236748642786177841 := rfl
  have hBridge19 : (q11EdgeS002G006082P02LogP0 * (q11EdgeS002G006082P02LogY ^ 2)) = q11EdgeS002G006082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P02LogY ^ 2) 0 q11EdgeS002G006082P02LogP0 q11EdgeS002G006082P02LogP1 q11EdgeS002G006082P02LogP0_exact hBridge19
theorem q11EdgeS002G006082P02LogP2_exact : (q11EdgeS002G006082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G006082P02LogP2 := by
  have hBridge1 : q11EdgeS002G006082P02LogP2 = N3.frac (125963546644177433101842434153823957453311841) (19193128026405770153267814516509072559441679421281) := rfl
  have hBridge2 : q11EdgeS002G006082P02LogP1 = N3.frac (11223348281336431604529) (4380996236748642786177841) := rfl
  have hBridge3 : q11EdgeS002G006082P02LogY = N3.frac (-105940305273) (2093082950279) := rfl
  have hInt4 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105940305273 : Int) * (-105940305273 : Int) * (4380996236748642786177841 : Int) = (11223348281336431604529 : Int) * 2093082950279 * 2093082950279 := rfl
  have hBridge8 : (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogY) = N3.frac (11223348281336431604529) (4380996236748642786177841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P02LogY ^ 2) = (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogY) := pow_two q11EdgeS002G006082P02LogY
  have hBridge10 : (q11EdgeS002G006082P02LogY ^ 2) = N3.frac (11223348281336431604529) (4380996236748642786177841) := hBridge9.trans hBridge8
  have hInt11 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19193128026405770153267814516509072559441679421281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11223348281336431604529 : Int) * (11223348281336431604529 : Int) * (19193128026405770153267814516509072559441679421281 : Int) = (125963546644177433101842434153823957453311841 : Int) * 4380996236748642786177841 * 4380996236748642786177841 := rfl
  have hBridge15 : (q11EdgeS002G006082P02LogP1 * (q11EdgeS002G006082P02LogY ^ 2)) = N3.frac (125963546644177433101842434153823957453311841) (19193128026405770153267814516509072559441679421281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19193128026405770153267814516509072559441679421281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19193128026405770153267814516509072559441679421281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (125963546644177433101842434153823957453311841 : Int) * 19193128026405770153267814516509072559441679421281 = (125963546644177433101842434153823957453311841 : Int) * 19193128026405770153267814516509072559441679421281 := rfl
  have hBridge19 : (q11EdgeS002G006082P02LogP1 * (q11EdgeS002G006082P02LogY ^ 2)) = q11EdgeS002G006082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P02LogY ^ 2) 1 q11EdgeS002G006082P02LogP1 q11EdgeS002G006082P02LogP2 q11EdgeS002G006082P02LogP1_exact hBridge19
theorem q11EdgeS002G006082P02LogP3_exact : (q11EdgeS002G006082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G006082P02LogP3 := by
  have hBridge1 : q11EdgeS002G006082P02LogP3 = N3.frac (1413732754739970230572219928547001210048754612851313652272624927889) (84085021655118584491303860912134498976362780282757778757826343238826034321) := rfl
  have hBridge2 : q11EdgeS002G006082P02LogP2 = N3.frac (125963546644177433101842434153823957453311841) (19193128026405770153267814516509072559441679421281) := rfl
  have hBridge3 : q11EdgeS002G006082P02LogY = N3.frac (-105940305273) (2093082950279) := rfl
  have hInt4 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105940305273 : Int) * (-105940305273 : Int) * (4380996236748642786177841 : Int) = (11223348281336431604529 : Int) * 2093082950279 * 2093082950279 := rfl
  have hBridge8 : (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogY) = N3.frac (11223348281336431604529) (4380996236748642786177841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P02LogY ^ 2) = (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogY) := pow_two q11EdgeS002G006082P02LogY
  have hBridge10 : (q11EdgeS002G006082P02LogY ^ 2) = N3.frac (11223348281336431604529) (4380996236748642786177841) := hBridge9.trans hBridge8
  have hInt11 : (19193128026405770153267814516509072559441679421281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (84085021655118584491303860912134498976362780282757778757826343238826034321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (125963546644177433101842434153823957453311841 : Int) * (11223348281336431604529 : Int) * (84085021655118584491303860912134498976362780282757778757826343238826034321 : Int) = (1413732754739970230572219928547001210048754612851313652272624927889 : Int) * 19193128026405770153267814516509072559441679421281 * 4380996236748642786177841 := rfl
  have hBridge15 : (q11EdgeS002G006082P02LogP2 * (q11EdgeS002G006082P02LogY ^ 2)) = N3.frac (1413732754739970230572219928547001210048754612851313652272624927889) (84085021655118584491303860912134498976362780282757778757826343238826034321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (84085021655118584491303860912134498976362780282757778757826343238826034321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (84085021655118584491303860912134498976362780282757778757826343238826034321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1413732754739970230572219928547001210048754612851313652272624927889 : Int) * 84085021655118584491303860912134498976362780282757778757826343238826034321 = (1413732754739970230572219928547001210048754612851313652272624927889 : Int) * 84085021655118584491303860912134498976362780282757778757826343238826034321 := rfl
  have hBridge19 : (q11EdgeS002G006082P02LogP2 * (q11EdgeS002G006082P02LogY ^ 2)) = q11EdgeS002G006082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P02LogY ^ 2) 2 q11EdgeS002G006082P02LogP2 q11EdgeS002G006082P02LogP3 q11EdgeS002G006082P02LogP2_exact hBridge19
theorem q11EdgeS002G006082P02LogP4_exact : (q11EdgeS002G006082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G006082P02LogP4 := by
  have hBridge1 : q11EdgeS002G006082P02LogP4 = N3.frac (15866815083179863868336269596253034898880147359023618660545554383520279480641299190809281) (368376163438002653677762261978442826131526035838110135847802949731637564457685396167341119075680961) := rfl
  have hBridge2 : q11EdgeS002G006082P02LogP3 = N3.frac (1413732754739970230572219928547001210048754612851313652272624927889) (84085021655118584491303860912134498976362780282757778757826343238826034321) := rfl
  have hBridge3 : q11EdgeS002G006082P02LogY = N3.frac (-105940305273) (2093082950279) := rfl
  have hInt4 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105940305273 : Int) * (-105940305273 : Int) * (4380996236748642786177841 : Int) = (11223348281336431604529 : Int) * 2093082950279 * 2093082950279 := rfl
  have hBridge8 : (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogY) = N3.frac (11223348281336431604529) (4380996236748642786177841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P02LogY ^ 2) = (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogY) := pow_two q11EdgeS002G006082P02LogY
  have hBridge10 : (q11EdgeS002G006082P02LogY ^ 2) = N3.frac (11223348281336431604529) (4380996236748642786177841) := hBridge9.trans hBridge8
  have hInt11 : (84085021655118584491303860912134498976362780282757778757826343238826034321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (368376163438002653677762261978442826131526035838110135847802949731637564457685396167341119075680961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1413732754739970230572219928547001210048754612851313652272624927889 : Int) * (11223348281336431604529 : Int) * (368376163438002653677762261978442826131526035838110135847802949731637564457685396167341119075680961 : Int) = (15866815083179863868336269596253034898880147359023618660545554383520279480641299190809281 : Int) * 84085021655118584491303860912134498976362780282757778757826343238826034321 * 4380996236748642786177841 := rfl
  have hBridge15 : (q11EdgeS002G006082P02LogP3 * (q11EdgeS002G006082P02LogY ^ 2)) = N3.frac (15866815083179863868336269596253034898880147359023618660545554383520279480641299190809281) (368376163438002653677762261978442826131526035838110135847802949731637564457685396167341119075680961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (368376163438002653677762261978442826131526035838110135847802949731637564457685396167341119075680961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (368376163438002653677762261978442826131526035838110135847802949731637564457685396167341119075680961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15866815083179863868336269596253034898880147359023618660545554383520279480641299190809281 : Int) * 368376163438002653677762261978442826131526035838110135847802949731637564457685396167341119075680961 = (15866815083179863868336269596253034898880147359023618660545554383520279480641299190809281 : Int) * 368376163438002653677762261978442826131526035838110135847802949731637564457685396167341119075680961 := rfl
  have hBridge19 : (q11EdgeS002G006082P02LogP3 * (q11EdgeS002G006082P02LogY ^ 2)) = q11EdgeS002G006082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P02LogY ^ 2) 3 q11EdgeS002G006082P02LogP3 q11EdgeS002G006082P02LogP4 q11EdgeS002G006082P02LogP3_exact hBridge19
theorem q11EdgeS002G006082P02LogP5_exact : (q11EdgeS002G006082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G006082P02LogP5 := by
  have hBridge1 : q11EdgeS002G006082P02LogP5 = N3.frac (178078791794089695217705021903787227251373238224240501573493748165249510085440655111858701990863076736854833649) (1613854585729792602478018056837094850409328231672089115046108730459424396940747324862370598997537295414834447447735523785201) := rfl
  have hBridge2 : q11EdgeS002G006082P02LogP4 = N3.frac (15866815083179863868336269596253034898880147359023618660545554383520279480641299190809281) (368376163438002653677762261978442826131526035838110135847802949731637564457685396167341119075680961) := rfl
  have hBridge3 : q11EdgeS002G006082P02LogY = N3.frac (-105940305273) (2093082950279) := rfl
  have hInt4 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105940305273 : Int) * (-105940305273 : Int) * (4380996236748642786177841 : Int) = (11223348281336431604529 : Int) * 2093082950279 * 2093082950279 := rfl
  have hBridge8 : (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogY) = N3.frac (11223348281336431604529) (4380996236748642786177841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P02LogY ^ 2) = (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogY) := pow_two q11EdgeS002G006082P02LogY
  have hBridge10 : (q11EdgeS002G006082P02LogY ^ 2) = N3.frac (11223348281336431604529) (4380996236748642786177841) := hBridge9.trans hBridge8
  have hInt11 : (368376163438002653677762261978442826131526035838110135847802949731637564457685396167341119075680961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1613854585729792602478018056837094850409328231672089115046108730459424396940747324862370598997537295414834447447735523785201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15866815083179863868336269596253034898880147359023618660545554383520279480641299190809281 : Int) * (11223348281336431604529 : Int) * (1613854585729792602478018056837094850409328231672089115046108730459424396940747324862370598997537295414834447447735523785201 : Int) = (178078791794089695217705021903787227251373238224240501573493748165249510085440655111858701990863076736854833649 : Int) * 368376163438002653677762261978442826131526035838110135847802949731637564457685396167341119075680961 * 4380996236748642786177841 := rfl
  have hBridge15 : (q11EdgeS002G006082P02LogP4 * (q11EdgeS002G006082P02LogY ^ 2)) = N3.frac (178078791794089695217705021903787227251373238224240501573493748165249510085440655111858701990863076736854833649) (1613854585729792602478018056837094850409328231672089115046108730459424396940747324862370598997537295414834447447735523785201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1613854585729792602478018056837094850409328231672089115046108730459424396940747324862370598997537295414834447447735523785201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1613854585729792602478018056837094850409328231672089115046108730459424396940747324862370598997537295414834447447735523785201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178078791794089695217705021903787227251373238224240501573493748165249510085440655111858701990863076736854833649 : Int) * 1613854585729792602478018056837094850409328231672089115046108730459424396940747324862370598997537295414834447447735523785201 = (178078791794089695217705021903787227251373238224240501573493748165249510085440655111858701990863076736854833649 : Int) * 1613854585729792602478018056837094850409328231672089115046108730459424396940747324862370598997537295414834447447735523785201 := rfl
  have hBridge19 : (q11EdgeS002G006082P02LogP4 * (q11EdgeS002G006082P02LogY ^ 2)) = q11EdgeS002G006082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P02LogY ^ 2) 4 q11EdgeS002G006082P02LogP4 q11EdgeS002G006082P02LogP5 q11EdgeS002G006082P02LogP4_exact hBridge19
theorem q11EdgeS002G006082P02LogP6_exact : (q11EdgeS002G006082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G006082P02LogP6 := by
  have hBridge1 : q11EdgeS002G006082P02LogP6 = N3.frac (1998640301824664820437314893089974802849568415239428578819880640281458243865107682194869193185335919087268098185166832562482449996321) (7070290866741761298063478670245452592864372288446616912312664890166666192462965508464840260628627901280863750506256853046366938389710875495469931041) := rfl
  have hBridge2 : q11EdgeS002G006082P02LogP5 = N3.frac (178078791794089695217705021903787227251373238224240501573493748165249510085440655111858701990863076736854833649) (1613854585729792602478018056837094850409328231672089115046108730459424396940747324862370598997537295414834447447735523785201) := rfl
  have hBridge3 : q11EdgeS002G006082P02LogY = N3.frac (-105940305273) (2093082950279) := rfl
  have hInt4 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105940305273 : Int) * (-105940305273 : Int) * (4380996236748642786177841 : Int) = (11223348281336431604529 : Int) * 2093082950279 * 2093082950279 := rfl
  have hBridge8 : (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogY) = N3.frac (11223348281336431604529) (4380996236748642786177841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P02LogY ^ 2) = (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogY) := pow_two q11EdgeS002G006082P02LogY
  have hBridge10 : (q11EdgeS002G006082P02LogY ^ 2) = N3.frac (11223348281336431604529) (4380996236748642786177841) := hBridge9.trans hBridge8
  have hInt11 : (1613854585729792602478018056837094850409328231672089115046108730459424396940747324862370598997537295414834447447735523785201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7070290866741761298063478670245452592864372288446616912312664890166666192462965508464840260628627901280863750506256853046366938389710875495469931041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (178078791794089695217705021903787227251373238224240501573493748165249510085440655111858701990863076736854833649 : Int) * (11223348281336431604529 : Int) * (7070290866741761298063478670245452592864372288446616912312664890166666192462965508464840260628627901280863750506256853046366938389710875495469931041 : Int) = (1998640301824664820437314893089974802849568415239428578819880640281458243865107682194869193185335919087268098185166832562482449996321 : Int) * 1613854585729792602478018056837094850409328231672089115046108730459424396940747324862370598997537295414834447447735523785201 * 4380996236748642786177841 := rfl
  have hBridge15 : (q11EdgeS002G006082P02LogP5 * (q11EdgeS002G006082P02LogY ^ 2)) = N3.frac (1998640301824664820437314893089974802849568415239428578819880640281458243865107682194869193185335919087268098185166832562482449996321) (7070290866741761298063478670245452592864372288446616912312664890166666192462965508464840260628627901280863750506256853046366938389710875495469931041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7070290866741761298063478670245452592864372288446616912312664890166666192462965508464840260628627901280863750506256853046366938389710875495469931041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7070290866741761298063478670245452592864372288446616912312664890166666192462965508464840260628627901280863750506256853046366938389710875495469931041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1998640301824664820437314893089974802849568415239428578819880640281458243865107682194869193185335919087268098185166832562482449996321 : Int) * 7070290866741761298063478670245452592864372288446616912312664890166666192462965508464840260628627901280863750506256853046366938389710875495469931041 = (1998640301824664820437314893089974802849568415239428578819880640281458243865107682194869193185335919087268098185166832562482449996321 : Int) * 7070290866741761298063478670245452592864372288446616912312664890166666192462965508464840260628627901280863750506256853046366938389710875495469931041 := rfl
  have hBridge19 : (q11EdgeS002G006082P02LogP5 * (q11EdgeS002G006082P02LogY ^ 2)) = q11EdgeS002G006082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P02LogY ^ 2) 5 q11EdgeS002G006082P02LogP5 q11EdgeS002G006082P02LogP6 q11EdgeS002G006082P02LogP5_exact hBridge19
def q11EdgeS002G006082P02LogPositive : QI := ⟨((1412849158671 : Rat) / 1099511627776), ((1412849158673 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G006082P02LogPositive_exact : logPos q11EdgeS002G006082P02LogArgument q11EdgeS002G006082P02LogK = q11EdgeS002G006082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G006082P02LogArgument q11EdgeS002G006082P02LogK q11EdgeS002G006082P02LogDown q11EdgeS002G006082P02LogUp q11EdgeS002G006082P02LogY q11EdgeS002G006082P02LogH0 q11EdgeS002G006082P02LogP6 q11EdgeS002G006082P02LogPositive
    q11EdgeS002G006082P02LogDown_exact q11EdgeS002G006082P02LogUp_exact q11EdgeS002G006082P02LogY_exact q11EdgeS002G006082P02LogH0_exact q11EdgeS002G006082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P02LogDown = N3.frac (993571322503) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G006082P02LogUp = N3.frac (124196415313) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G006082P02LogY = N3.frac (-105940305273) (2093082950279) := rfl
  have hBridge7 : q11EdgeS002G006082P02LogH0 = N3.frac (56533219607792318207055066256048274616437670478273367265360355453949175777356332666603301858925582890289416136022800458325092) (56484910500542741086730631989298319764326488108523119026613805566079853892926156370182970964913805339519205660670743332482035) := rfl
  have hBridge8 : q11EdgeS002G006082P02LogP6 = N3.frac (1998640301824664820437314893089974802849568415239428578819880640281458243865107682194869193185335919087268098185166832562482449996321) (7070290866741761298063478670245452592864372288446616912312664890166666192462965508464840260628627901280863750506256853046366938389710875495469931041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (993571322503 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 993571322502 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G006082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2093082950279 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2093082950278 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-105940305273 : Int) * 1 < (0 : Int) * 2093082950279 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105940305272 rfl
  have hBridge16 : q11EdgeS002G006082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G006082P02LogY) = N3.frac (105940305273) (2093082950279) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-105940305273) (2093082950279))
  have hInt18 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (56484910500542741086730631989298319764326488108523119026613805566079853892926156370182970964913805339519205660670743332482035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (118227603116721267144551781822722741887374021707574580297703902873402092274711142743590262534287183074977562255619276812371466029565737765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-105940305273 : Int) * (56533219607792318207055066256048274616437670478273367265360355453949175777356332666603301858925582890289416136022800458325092 : Int) * (118227603116721267144551781822722741887374021707574580297703902873402092274711142743590262534287183074977562255619276812371466029565737765 : Int) = (-5989146543315067520439769741486995395490343794245260442037921255143166175279866963599695930924344631186726412771187572643324560755810116 : Int) * 2093082950279 * 56484910500542741086730631989298319764326488108523119026613805566079853892926156370182970964913805339519205660670743332482035 := rfl
  have hBridge22 : (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogH0) = N3.frac (-5989146543315067520439769741486995395490343794245260442037921255143166175279866963599695930924344631186726412771187572643324560755810116) (118227603116721267144551781822722741887374021707574580297703902873402092274711142743590262534287183074977562255619276812371466029565737765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (118227603116721267144551781822722741887374021707574580297703902873402092274711142743590262534287183074977562255619276812371466029565737765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118227603116721267144551781822722741887374021707574580297703902873402092274711142743590262534287183074977562255619276812371466029565737765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5989146543315067520439769741486995395490343794245260442037921255143166175279866963599695930924344631186726412771187572643324560755810116 : Int) * (118227603116721267144551781822722741887374021707574580297703902873402092274711142743590262534287183074977562255619276812371466029565737765 : Int) = (-11978293086630135040879539482973990790980687588490520884075842510286332350559733927199391861848689262373452825542375145286649121511620232 : Int) * 1 * 118227603116721267144551781822722741887374021707574580297703902873402092274711142743590262534287183074977562255619276812371466029565737765 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogH0)) = N3.frac (-11978293086630135040879539482973990790980687588490520884075842510286332350559733927199391861848689262373452825542375145286649121511620232) (118227603116721267144551781822722741887374021707574580297703902873402092274711142743590262534287183074977562255619276812371466029565737765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7070290866741761298063478670245452592864372288446616912312664890166666192462965508464840260628627901280863750506256853046366938389710875495469931041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14798705266690513777767486624539139686156190572809255712819890069206705170142151479903005200857027774780646261915061073823251860187140664739870249162828961710439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (105940305273 : Int) * (1998640301824664820437314893089974802849568415239428578819880640281458243865107682194869193185335919087268098185166832562482449996321 : Int) * (14798705266690513777767486624539139686156190572809255712819890069206705170142151479903005200857027774780646261915061073823251860187140664739870249162828961710439 : Int) = (211736563706225849998032869134381288869761268206763889026258697112840386996671987284741909000357698535157209849330711522103867599315204466900633 : Int) * 2093082950279 * 7070290866741761298063478670245452592864372288446616912312664890166666192462965508464840260628627901280863750506256853046366938389710875495469931041 := rfl
  have hBridge32 : ((-q11EdgeS002G006082P02LogY) * q11EdgeS002G006082P02LogP6) = N3.frac (211736563706225849998032869134381288869761268206763889026258697112840386996671987284741909000357698535157209849330711522103867599315204466900633) (14798705266690513777767486624539139686156190572809255712819890069206705170142151479903005200857027774780646261915061073823251860187140664739870249162828961710439) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2093082950279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-105940305273 : Int) * (-105940305273 : Int) * (4380996236748642786177841 : Int) = (11223348281336431604529 : Int) * 2093082950279 * 2093082950279 := rfl
  have hBridge37 : (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogY) = N3.frac (11223348281336431604529) (4380996236748642786177841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G006082P02LogY ^ 2) = (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogY) := pow_two q11EdgeS002G006082P02LogY
  have hBridge39 : (q11EdgeS002G006082P02LogY ^ 2) = N3.frac (11223348281336431604529) (4380996236748642786177841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4380996236748642786177841 - (11223348281336431604529 : Int) * 1) * (4380996236748642786177841 : Int) = (4369772888467306354573312 : Int) * 1 * 4380996236748642786177841 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G006082P02LogY ^ 2)) = N3.frac (4369772888467306354573312) (4380996236748642786177841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14798705266690513777767486624539139686156190572809255712819890069206705170142151479903005200857027774780646261915061073823251860187140664739870249162828961710439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4380996236748642786177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14760793564797754366962368814361692773640750273654386243951519710376885781356682139241754167086006289438376767391221949069454047771686228885149896303561458843648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4369772888467306354573312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (211736563706225849998032869134381288869761268206763889026258697112840386996671987284741909000357698535157209849330711522103867599315204466900633 : Int) * 4380996236748642786177841 * (14760793564797754366962368814361692773640750273654386243951519710376885781356682139241754167086006289438376767391221949069454047771686228885149896303561458843648 : Int) = (211736563706225849998032869134381288869761268206763889026258697112840386996671987284741909000357698535157209849330711522103867599315204466900633 : Int) * 14798705266690513777767486624539139686156190572809255712819890069206705170142151479903005200857027774780646261915061073823251860187140664739870249162828961710439 * (4369772888467306354573312 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G006082P02LogY) * q11EdgeS002G006082P02LogP6) / ((1 : Rat) - (q11EdgeS002G006082P02LogY ^ 2))) = N3.frac (211736563706225849998032869134381288869761268206763889026258697112840386996671987284741909000357698535157209849330711522103867599315204466900633) (14760793564797754366962368814361692773640750273654386243951519710376885781356682139241754167086006289438376767391221949069454047771686228885149896303561458843648) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14760793564797754366962368814361692773640750273654386243951519710376885781356682139241754167086006289438376767391221949069454047771686228885149896303561458843648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7380396782398877183481184407180846386820375136827193121975759855188442890678341069620877083543003144719188383695610974534727023885843114442574948151780729421824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (211736563706225849998032869134381288869761268206763889026258697112840386996671987284741909000357698535157209849330711522103867599315204466900633 : Int) * (7380396782398877183481184407180846386820375136827193121975759855188442890678341069620877083543003144719188383695610974534727023885843114442574948151780729421824 : Int) = (211736563706225849998032869134381288869761268206763889026258697112840386996671987284741909000357698535157209849330711522103867599315204466900633 : Int) * 1 * 14760793564797754366962368814361692773640750273654386243951519710376885781356682139241754167086006289438376767391221949069454047771686228885149896303561458843648 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G006082P02LogY) * q11EdgeS002G006082P02LogP6) / ((1 : Rat) - (q11EdgeS002G006082P02LogY ^ 2)))) = N3.frac (211736563706225849998032869134381288869761268206763889026258697112840386996671987284741909000357698535157209849330711522103867599315204466900633) (7380396782398877183481184407180846386820375136827193121975759855188442890678341069620877083543003144719188383695610974534727023885843114442574948151780729421824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G006082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G006082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G006082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G006082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((124196415313 : Int) * 1099511627776 - (993571322503 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G006082P02LogUp - q11EdgeS002G006082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (993571322503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (993571322503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (993571322503 : Int) = (1 : Int) * 1099511627776 * (993571322503 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G006082P02LogUp - q11EdgeS002G006082P02LogDown) / q11EdgeS002G006082P02LogDown) = N3.frac (1) (993571322503) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (118227603116721267144551781822722741887374021707574580297703902873402092274711142743590262534287183074977562255619276812371466029565737765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7380396782398877183481184407180846386820375136827193121975759855188442890678341069620877083543003144719188383695610974534727023885843114442574948151780729421824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (258313887383960701421841454251329623538713129788951759269151594931595501173741937436730697924005110065171593429346384108715445836004509005490123185312325529763840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-11978293086630135040879539482973990790980687588490520884075842510286332350559733927199391861848689262373452825542375145286649121511620232 : Int) * 7380396782398877183481184407180846386820375136827193121975759855188442890678341069620877083543003144719188383695610974534727023885843114442574948151780729421824 - (211736563706225849998032869134381288869761268206763889026258697112840386996671987284741909000357698535157209849330711522103867599315204466900633 : Int) * 118227603116721267144551781822722741887374021707574580297703902873402092274711142743590262534287183074977562255619276812371466029565737765) * (258313887383960701421841454251329623538713129788951759269151594931595501173741937436730697924005110065171593429346384108715445836004509005490123185312325529763840 : Int) = (-26171210190035873341648738230498968479717137107949872848635229825655162096296718863213177494163552624119091569509922815344202080330888339581039784232468414746347 : Int) * 118227603116721267144551781822722741887374021707574580297703902873402092274711142743590262534287183074977562255619276812371466029565737765 * 7380396782398877183481184407180846386820375136827193121975759855188442890678341069620877083543003144719188383695610974534727023885843114442574948151780729421824 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082P02LogY) * q11EdgeS002G006082P02LogP6) / ((1 : Rat) - (q11EdgeS002G006082P02LogY ^ 2))))) = N3.frac (-26171210190035873341648738230498968479717137107949872848635229825655162096296718863213177494163552624119091569509922815344202080330888339581039784232468414746347) (258313887383960701421841454251329623538713129788951759269151594931595501173741937436730697924005110065171593429346384108715445836004509005490123185312325529763840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G006082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (258313887383960701421841454251329623538713129788951759269151594931595501173741937436730697924005110065171593429346384108715445836004509005490123185312325529763840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (24634731996913976804908891129620516160842240313430000235476645939979124181150621169732160370255003935353431075033796702262444099045229816960346525698883584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-26171210190035873341648738230498968479717137107949872848635229825655162096296718863213177494163552624119091569509922815344202080330888339581039784232468414746347 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 258313887383960701421841454251329623538713129788951759269151594931595501173741937436730697924005110065171593429346384108715445836004509005490123185312325529763840) * (24634731996913976804908891129620516160842240313430000235476645939979124181150621169732160370255003935353431075033796702262444099045229816960346525698883584000000000000000000000 : Int) = (31655108956270914144223593320232395269229903092242015954362630244934410304673928528712432627123536404640800728651936130232831733957028541507380017418279959022864153007248274181 : Int) * 258313887383960701421841454251329623538713129788951759269151594931595501173741937436730697924005110065171593429346384108715445836004509005490123185312325529763840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082P02LogY) * q11EdgeS002G006082P02LogP6) / ((1 : Rat) - (q11EdgeS002G006082P02LogY ^ 2))))) + ((q11EdgeS002G006082P02LogK : Rat) * L2.lo)) = N3.frac (31655108956270914144223593320232395269229903092242015954362630244934410304673928528712432627123536404640800728651936130232831733957028541507380017418279959022864153007248274181) (24634731996913976804908891129620516160842240313430000235476645939979124181150621169732160370255003935353431075033796702262444099045229816960346525698883584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (118227603116721267144551781822722741887374021707574580297703902873402092274711142743590262534287183074977562255619276812371466029565737765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7380396782398877183481184407180846386820375136827193121975759855188442890678341069620877083543003144719188383695610974534727023885843114442574948151780729421824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (258313887383960701421841454251329623538713129788951759269151594931595501173741937436730697924005110065171593429346384108715445836004509005490123185312325529763840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-11978293086630135040879539482973990790980687588490520884075842510286332350559733927199391861848689262373452825542375145286649121511620232 : Int) * 7380396782398877183481184407180846386820375136827193121975759855188442890678341069620877083543003144719188383695610974534727023885843114442574948151780729421824 + (211736563706225849998032869134381288869761268206763889026258697112840386996671987284741909000357698535157209849330711522103867599315204466900633 : Int) * 118227603116721267144551781822722741887374021707574580297703902873402092274711142743590262534287183074977562255619276812371466029565737765) * (258313887383960701421841454251329623538713129788951759269151594931595501173741937436730697924005110065171593429346384108715445836004509005490123185312325529763840 : Int) = (-26171210190035858520089278794689468617416297701259651965346455352182930258187920964386087727124442692185461544471025354339512627181081792310307832168155731702037 : Int) * 118227603116721267144551781822722741887374021707574580297703902873402092274711142743590262534287183074977562255619276812371466029565737765 * 7380396782398877183481184407180846386820375136827193121975759855188442890678341069620877083543003144719188383695610974534727023885843114442574948151780729421824 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082P02LogY) * q11EdgeS002G006082P02LogP6) / ((1 : Rat) - (q11EdgeS002G006082P02LogY ^ 2))))) = N3.frac (-26171210190035858520089278794689468617416297701259651965346455352182930258187920964386087727124442692185461544471025354339512627181081792310307832168155731702037) (258313887383960701421841454251329623538713129788951759269151594931595501173741937436730697924005110065171593429346384108715445836004509005490123185312325529763840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (258313887383960701421841454251329623538713129788951759269151594931595501173741937436730697924005110065171593429346384108715445836004509005490123185312325529763840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (993571322503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (258313887383960701421841454251329623538713129788951759269151594931595501173741937436730697924005110065171593429346384108715445836004509005490123185312325529763840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-26171210190035858520089278794689468617416297701259651965346455352182930258187920964386087727124442692185461544471025354339512627181081792310307832168155731702037 : Int) * 993571322503 + (1 : Int) * 258313887383960701421841454251329623538713129788951759269151594931595501173741937436730697924005110065171593429346384108715445836004509005490123185312325529763840) * (258313887383960701421841454251329623538713129788951759269151594931595501173741937436730697924005110065171593429346384108715445836004509005490123185312325529763840 : Int) = (-26171210189775873271387436611965101663172651520865810947206793580478833384340715888122224120888022651886546969121780761278807968679292826012421208023368719380757 : Int) * 258313887383960701421841454251329623538713129788951759269151594931595501173741937436730697924005110065171593429346384108715445836004509005490123185312325529763840 * 993571322503 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082P02LogY) * q11EdgeS002G006082P02LogP6) / ((1 : Rat) - (q11EdgeS002G006082P02LogY ^ 2))))) + ((q11EdgeS002G006082P02LogUp - q11EdgeS002G006082P02LogDown) / q11EdgeS002G006082P02LogDown)) = N3.frac (-26171210189775873271387436611965101663172651520865810947206793580478833384340715888122224120888022651886546969121780761278807968679292826012421208023368719380757) (258313887383960701421841454251329623538713129788951759269151594931595501173741937436730697924005110065171593429346384108715445836004509005490123185312325529763840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G006082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (258313887383960701421841454251329623538713129788951759269151594931595501173741937436730697924005110065171593429346384108715445836004509005490123185312325529763840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (24634731996913976804908891129620516160842240313430000235476645939979124181150621169732160370255003935353431075033796702262444099045229816960346525698883584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-26171210189775873271387436611965101663172651520865810947206793580478833384340715888122224120888022651886546969121780761278807968679292826012421208023368719380757 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 258313887383960701421841454251329623538713129788951759269151594931595501173741937436730697924005110065171593429346384108715445836004509005490123185312325529763840) * (24634731996913976804908891129620516160842240313430000235476645939979124181150621169732160370255003935353431075033796702262444099045229816960346525698883584000000000000000000000 : Int) = (31655108956295709683200065163313086437002975191506801830494247076213614885981750390451986495953551000350220550985858733286471841923479068868873077328206250810638262501517135099 : Int) * 258313887383960701421841454251329623538713129788951759269151594931595501173741937436730697924005110065171593429346384108715445836004509005490123185312325529763840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082P02LogY) * q11EdgeS002G006082P02LogP6) / ((1 : Rat) - (q11EdgeS002G006082P02LogY ^ 2))))) + ((q11EdgeS002G006082P02LogUp - q11EdgeS002G006082P02LogDown) / q11EdgeS002G006082P02LogDown)) + ((q11EdgeS002G006082P02LogK : Rat) * L2.hi)) = N3.frac (31655108956295709683200065163313086437002975191506801830494247076213614885981750390451986495953551000350220550985858733286471841923479068868873077328206250810638262501517135099) (24634731996913976804908891129620516160842240313430000235476645939979124181150621169732160370255003935353431075033796702262444099045229816960346525698883584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (24634731996913976804908891129620516160842240313430000235476645939979124181150621169732160370255003935353431075033796702262444099045229816960346525698883584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1412849158671 : Int) * 24634731996913976804908891129620516160842240313430000235476645939979124181150621169732160370255003935353431075033796702262444099045229816960346525698883584000000000000000000000 ≤ (31655108956270914144223593320232395269229903092242015954362630244934410304673928528712432627123536404640800728651936130232831733957028541507380017418279959022864153007248274181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10593316382489583940680291731694373337379664376506606224189489804612341128166881731301397116312242349450433003938718104779484040601668266302678864934786410719075471318063251456 rfl
  have hInt115 : (31655108956270914144223593320232395269229903092242015954362630244934410304673928528712432627123536404640800728651936130232831733957028541507380017418279959022864153007248274181 : Int) * 1099511627776 < ((1412849158671 : Int)+1) * 24634731996913976804908891129620516160842240313430000235476645939979124181150621169732160370255003935353431075033796702262444099045229816960346525698883584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14041415614424392864228599397926142823462575936923394011287156135366783052983739438430763253942761585902998071095078597482960058443561550657667660764097173280924528681936748543 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082P02LogY) * q11EdgeS002G006082P02LogP6) / ((1 : Rat) - (q11EdgeS002G006082P02LogY ^ 2))))) + ((q11EdgeS002G006082P02LogK : Rat) * L2.lo))) = N3.frac (1412849158671) 1099511627776 := root129_rdn_cert (1412849158671 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (24634731996913976804908891129620516160842240313430000235476645939979124181150621169732160370255003935353431075033796702262444099045229816960346525698883584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1412849158673 : Int)-1) * 24634731996913976804908891129620516160842240313430000235476645939979124181150621169732160370255003935353431075033796702262444099045229816960346525698883584000000000000000000000 < (31655108956295709683200065163313086437002975191506801830494247076213614885981750390451986495953551000350220550985858733286471841923479068868873077328206250810638262501517135099 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13221567807179416286852988995390674019371595564644934167230225396912975069311949842896973520359972765028962635611864754789444477765299132632477362990955092551486882257592909823 rfl
  have hInt119 : (31655108956295709683200065163313086437002975191506801830494247076213614885981750390451986495953551000350220550985858733286471841923479068868873077328206250810638262501517135099 : Int) * 1099511627776 ≤ (1412849158673 : Int) * 24634731996913976804908891129620516160842240313430000235476645939979124181150621169732160370255003935353431075033796702262444099045229816960346525698883584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11413164189734560518055902134229842141470644748785066068246420543066149111838671326835186849895031170324468439421931947472999621279930684327869162707928491448513117742407090176 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082P02LogY) * q11EdgeS002G006082P02LogP6) / ((1 : Rat) - (q11EdgeS002G006082P02LogY ^ 2))))) + ((q11EdgeS002G006082P02LogUp - q11EdgeS002G006082P02LogDown) / q11EdgeS002G006082P02LogDown)) + ((q11EdgeS002G006082P02LogK : Rat) * L2.hi))) = N3.frac (1412849158673) 1099511627776 := root129_rup_cert (1412849158673 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G006082P02LogPositive.lo = N3.frac (1412849158671) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G006082P02LogPositive.hi = N3.frac (1412849158673) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1412849158671 : Int) * 1099511627776 = (1412849158671 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082P02LogY) * q11EdgeS002G006082P02LogP6) / ((1 : Rat) - (q11EdgeS002G006082P02LogY ^ 2))))) + ((q11EdgeS002G006082P02LogK : Rat) * L2.lo))) = q11EdgeS002G006082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1412849158673 : Int) * 1099511627776 = (1412849158673 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G006082P02LogY * q11EdgeS002G006082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082P02LogY) * q11EdgeS002G006082P02LogP6) / ((1 : Rat) - (q11EdgeS002G006082P02LogY ^ 2))))) + ((q11EdgeS002G006082P02LogUp - q11EdgeS002G006082P02LogDown) / q11EdgeS002G006082P02LogDown)) + ((q11EdgeS002G006082P02LogK : Rat) * L2.hi))) = q11EdgeS002G006082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G006082P02LogValue : QI := ⟨((1412849158671 : Rat) / 1099511627776), ((1412849158673 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G006082P02LogValue_exact : logI q11EdgeS002G006082P02LogArgument = q11EdgeS002G006082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G006082P02LogArgument q11EdgeS002G006082P02LogK q11EdgeS002G006082P02LogPositive q11EdgeS002G006082P02LogValue q11EdgeS002G006082P02LogK_exact q11EdgeS002G006082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P02LogArgument = N3.frac (5697774287667808022163475387173421002147961) (1576325961670577673545581288083474025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1576325961670577673545581288083474025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576325961670577673545581288083474024999999 rfl
  have hInt7 : (0 : Int) * 1576325961670577673545581288083474025000000 < (5697774287667808022163475387173421002147961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5697774287667808022163475387173421002147960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G006082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082P02LogPositive.lo = N3.frac (1412849158671) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G006082P02LogPositive.hi = N3.frac (1412849158673) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G006082P02LogValue.lo = N3.frac (1412849158671) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G006082P02LogValue.hi = N3.frac (1412849158673) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1412849158671 : Int) * 1099511627776 = (1412849158671 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G006082P02LogPositive.lo = q11EdgeS002G006082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1412849158673 : Int) * 1099511627776 = (1412849158673 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G006082P02LogPositive.hi = q11EdgeS002G006082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G006082P02AtanMagnitude : Rat := ((2379412063475614356469 : Rat) / 190190745975000000000)
def q11EdgeS002G006082P02AtanReduced : Rat := ((190190745975000000000 : Rat) / 2379412063475614356469)
def q11EdgeS002G006082P02AtanRatio : Rat := ((190190745975000000000 : Rat) / 2379412063475614356469)
def q11EdgeS002G006082P02AtanDown : Rat := ((87885969775 : Rat) / 1099511627776)
def q11EdgeS002G006082P02AtanUp : Rat := ((5492873111 : Rat) / 68719476736)
def q11EdgeS002G006082P02AtanIndex : Nat := 0
theorem q11EdgeS002G006082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G006082P02AtanArgument = q11EdgeS002G006082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G006082P02AtanArgument = N3.frac (2379412063475614356469) (190190745975000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt5 : (0 : Int) * 190190745975000000000 ≤ (2379412063475614356469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2379412063475614356469 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G006082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G006082P02AtanMagnitude = N3.frac (2379412063475614356469) (190190745975000000000) := rfl
  have hInt8 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2379412063475614356469 : Int) * 190190745975000000000 = (2379412063475614356469 : Int) * 190190745975000000000 := rfl
  have hBridge11 : q11EdgeS002G006082P02AtanArgument = q11EdgeS002G006082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G006082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G006082P02AtanMagnitude = q11EdgeS002G006082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G006082P02AtanMagnitude = N3.frac (2379412063475614356469) (190190745975000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt5 : (1 : Int) * 190190745975000000000 < (2379412063475614356469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2189221317500614356468 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G006082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (190190745975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2379412063475614356469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2379412063475614356469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 190190745975000000000 * (2379412063475614356469 : Int) = (190190745975000000000 : Int) * 1 * (2379412063475614356469 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G006082P02AtanMagnitude) = N3.frac (190190745975000000000) (2379412063475614356469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G006082P02AtanReduced = N3.frac (190190745975000000000) (2379412063475614356469) := rfl
  have hInt14 : (2379412063475614356469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2379412063475614356469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (190190745975000000000 : Int) * 2379412063475614356469 = (190190745975000000000 : Int) * 2379412063475614356469 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G006082P02AtanMagnitude) = q11EdgeS002G006082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G006082P02AtanIndex_exact : atIdx q11EdgeS002G006082P02AtanReduced = q11EdgeS002G006082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G006082P02AtanReduced = N3.frac (190190745975000000000) (2379412063475614356469) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2379412063475614356469 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2379412063475614356468 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (190190745975000000000 : Int) * 8 < (1 : Int) * 2379412063475614356469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 857886095675614356468 rfl
  have hBridge13 : q11EdgeS002G006082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G006082P02AtanIndex]
theorem q11EdgeS002G006082P02AtanRatio_exact : (q11EdgeS002G006082P02AtanReduced - (q11EdgeS002G006082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G006082P02AtanReduced * ((q11EdgeS002G006082P02AtanIndex : Rat) / 4)) = q11EdgeS002G006082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G006082P02AtanReduced = N3.frac (190190745975000000000) (2379412063475614356469) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G006082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G006082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G006082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G006082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2379412063475614356469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2379412063475614356469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((190190745975000000000 : Int) * 1 - (0 : Int) * 2379412063475614356469) * (2379412063475614356469 : Int) = (190190745975000000000 : Int) * 2379412063475614356469 * 1 := rfl
  have hBridge16 : (q11EdgeS002G006082P02AtanReduced - ((q11EdgeS002G006082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (190190745975000000000) (2379412063475614356469) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2379412063475614356469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (190190745975000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2379412063475614356469 * 1 := rfl
  have hBridge22 : (q11EdgeS002G006082P02AtanReduced * ((q11EdgeS002G006082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G006082P02AtanReduced * ((q11EdgeS002G006082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2379412063475614356469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2379412063475614356469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (190190745975000000000 : Int) * 1 * (2379412063475614356469 : Int) = (190190745975000000000 : Int) * 2379412063475614356469 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G006082P02AtanReduced - ((q11EdgeS002G006082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082P02AtanReduced * ((q11EdgeS002G006082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (190190745975000000000) (2379412063475614356469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G006082P02AtanRatio = N3.frac (190190745975000000000) (2379412063475614356469) := rfl
  have hInt35 : (2379412063475614356469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2379412063475614356469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (190190745975000000000 : Int) * 2379412063475614356469 = (190190745975000000000 : Int) * 2379412063475614356469 := rfl
  have hBridge38 : ((q11EdgeS002G006082P02AtanReduced - ((q11EdgeS002G006082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082P02AtanReduced * ((q11EdgeS002G006082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G006082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G006082P02AtanDown_exact : rdn q11EdgeS002G006082P02AtanRatio = q11EdgeS002G006082P02AtanDown := by
  have hBridge1 : q11EdgeS002G006082P02AtanRatio = N3.frac (190190745975000000000) (2379412063475614356469) := rfl
  have hInt2 : 0 < (2379412063475614356469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (87885969775 : Int) * 2379412063475614356469 ≤ (190190745975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2015745419409390275525 rfl
  have hInt4 : (190190745975000000000 : Int) * 1099511627776 < ((87885969775 : Int)+1) * 2379412063475614356469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363666644066224080943 rfl
  have hBridge5 : (rdn q11EdgeS002G006082P02AtanRatio) = N3.frac (87885969775) 1099511627776 := root129_rdn_cert (87885969775 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082P02AtanDown = N3.frac (87885969775) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87885969775 : Int) * 1099511627776 = (87885969775 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G006082P02AtanRatio) = q11EdgeS002G006082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G006082P02AtanUp_exact : rup q11EdgeS002G006082P02AtanRatio = q11EdgeS002G006082P02AtanUp := by
  have hBridge1 : q11EdgeS002G006082P02AtanRatio = N3.frac (190190745975000000000) (2379412063475614356469) := rfl
  have hInt2 : 0 < (2379412063475614356469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((87885969776 : Int)-1) * 2379412063475614356469 < (190190745975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2015745419409390275524 rfl
  have hInt4 : (190190745975000000000 : Int) * 1099511627776 ≤ (87885969776 : Int) * 2379412063475614356469 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 363666644066224080944 rfl
  have hBridge5 : (rup q11EdgeS002G006082P02AtanRatio) = N3.frac (87885969776) 1099511627776 := root129_rup_cert (87885969776 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082P02AtanUp = N3.frac (5492873111) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87885969776 : Int) * 68719476736 = (5492873111 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G006082P02AtanRatio) = q11EdgeS002G006082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G006082P02AtanH0 : Rat := ((1785702614574360087607051918748160193146968844737262083518332978618235425666654404221901264155273599807592381158649446340193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G006082P02AtanH1 : Rat := ((491530116678601016654550472451013960985542268287506925211568341193979634653352432467103639615082431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G006082P02AtanH2 : Rat := ((1218864802964655831462199083445881548482548688345228655639921661961653257893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G006082P02AtanH3 : Rat := ((143973419661044258762294239133695057223696044543999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G006082P02AtanH4 : Rat := ((13228668522611290999812311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G006082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082P02AtanP1 : Rat := ((7723943683292213550625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G006082P02AtanP2 : Rat := ((59659306022669686505959327662918869437890625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G006082P02AtanP3 : Rat := ((460805119903396637524002646592391380294516359803428692441650390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G006082P02AtanP4 : Rat := ((3559232795106551528880111391471157799712140059189353454440945306029826933154449462890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G006082P02AtanP5 : Rat := ((27491313665129738045966556993943568943430059791520399764896386425177881352177976142528102097740268707275390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G006082P02AtanP6 : Rat := ((212341358529183751933021294528317935678288271580870466267742352360699437134011856724939544333354674834105524267320692539215087890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G006082P02AtanH6_exact : hsum (-q11EdgeS002G006082P02AtanDown ^ 2) 6 0 = q11EdgeS002G006082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G006082P02AtanDown = N3.frac (87885969775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87885969775 : Int) * (87885969775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7723943683292213550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanDown) = N3.frac (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P02AtanDown ^ 2) = (q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanDown) := pow_two q11EdgeS002G006082P02AtanDown
  have hBridge8 : (q11EdgeS002G006082P02AtanDown ^ 2) = N3.frac (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P02AtanDown ^ 2)) = N3.frac (-7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G006082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G006082P02AtanH5_exact : hsum (-q11EdgeS002G006082P02AtanDown ^ 2) 5 1 = q11EdgeS002G006082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G006082P02AtanDown = N3.frac (87885969775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87885969775 : Int) * (87885969775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7723943683292213550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanDown) = N3.frac (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P02AtanDown ^ 2) = (q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanDown) := pow_two q11EdgeS002G006082P02AtanDown
  have hBridge8 : (q11EdgeS002G006082P02AtanDown ^ 2) = N3.frac (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P02AtanDown ^ 2)) = N3.frac (-7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7723943683292213550625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P02AtanDown ^ 2)) * q11EdgeS002G006082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082P02AtanDown ^ 2)) * q11EdgeS002G006082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082P02AtanDown ^ 2)) * q11EdgeS002G006082P02AtanH6)) = q11EdgeS002G006082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P02AtanDown ^ 2) 5 0 q11EdgeS002G006082P02AtanH6 q11EdgeS002G006082P02AtanH5 q11EdgeS002G006082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_13ddcf6b6ccba433 : q11EdgeS002G006082P02AtanH4 = N3.frac (13228668522611290999812311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G006082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P02AtanH4_exact : hsum (-q11EdgeS002G006082P02AtanDown ^ 2) 4 2 = q11EdgeS002G006082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G006082P02AtanDown = N3.frac (87885969775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87885969775 : Int) * (87885969775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7723943683292213550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanDown) = N3.frac (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P02AtanDown ^ 2) = (q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanDown) := pow_two q11EdgeS002G006082P02AtanDown
  have hBridge8 : (q11EdgeS002G006082P02AtanDown ^ 2) = N3.frac (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P02AtanDown ^ 2)) = N3.frac (-7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P02AtanH4 = N3.frac (13228668522611290999812311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_13ddcf6b6ccba433
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7723943683292213550625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7723943683292213550625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P02AtanDown ^ 2)) * q11EdgeS002G006082P02AtanH5) = N3.frac (-7723943683292213550625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7723943683292213550625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13228668522611290999812311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082P02AtanDown ^ 2)) * q11EdgeS002G006082P02AtanH5)) = N3.frac (13228668522611290999812311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13228668522611290999812311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13228668522611290999812311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082P02AtanDown ^ 2)) * q11EdgeS002G006082P02AtanH5)) = q11EdgeS002G006082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P02AtanDown ^ 2) 4 1 q11EdgeS002G006082P02AtanH5 q11EdgeS002G006082P02AtanH4 q11EdgeS002G006082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_959728e9fe2cd8f9 : q11EdgeS002G006082P02AtanH3 = N3.frac (143973419661044258762294239133695057223696044543999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G006082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P02AtanH3_exact : hsum (-q11EdgeS002G006082P02AtanDown ^ 2) 3 3 = q11EdgeS002G006082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G006082P02AtanDown = N3.frac (87885969775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87885969775 : Int) * (87885969775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7723943683292213550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanDown) = N3.frac (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P02AtanDown ^ 2) = (q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanDown) := pow_two q11EdgeS002G006082P02AtanDown
  have hBridge8 : (q11EdgeS002G006082P02AtanDown ^ 2) = N3.frac (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P02AtanDown ^ 2)) = N3.frac (-7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P02AtanH3 = N3.frac (143973419661044258762294239133695057223696044543999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_959728e9fe2cd8f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P02AtanH4 = N3.frac (13228668522611290999812311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_13ddcf6b6ccba433
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7723943683292213550625 : Int) * (13228668522611290999812311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-102177490673590019981508472173851674605896744375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P02AtanDown ^ 2)) * q11EdgeS002G006082P02AtanH4) = N3.frac (-102177490673590019981508472173851674605896744375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-102177490673590019981508472173851674605896744375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143973419661044258762294239133695057223696044543999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082P02AtanDown ^ 2)) * q11EdgeS002G006082P02AtanH4)) = N3.frac (143973419661044258762294239133695057223696044543999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143973419661044258762294239133695057223696044543999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143973419661044258762294239133695057223696044543999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082P02AtanDown ^ 2)) * q11EdgeS002G006082P02AtanH4)) = q11EdgeS002G006082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P02AtanDown ^ 2) 3 2 q11EdgeS002G006082P02AtanH4 q11EdgeS002G006082P02AtanH3 q11EdgeS002G006082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9ab77fac0fbf898f : q11EdgeS002G006082P02AtanH2 = N3.frac (1218864802964655831462199083445881548482548688345228655639921661961653257893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G006082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P02AtanH2_exact : hsum (-q11EdgeS002G006082P02AtanDown ^ 2) 2 4 = q11EdgeS002G006082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G006082P02AtanDown = N3.frac (87885969775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87885969775 : Int) * (87885969775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7723943683292213550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanDown) = N3.frac (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P02AtanDown ^ 2) = (q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanDown) := pow_two q11EdgeS002G006082P02AtanDown
  have hBridge8 : (q11EdgeS002G006082P02AtanDown ^ 2) = N3.frac (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P02AtanDown ^ 2)) = N3.frac (-7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P02AtanH2 = N3.frac (1218864802964655831462199083445881548482548688345228655639921661961653257893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9ab77fac0fbf898f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P02AtanH3 = N3.frac (143973419661044258762294239133695057223696044543999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_959728e9fe2cd8f9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7723943683292213550625 : Int) * (143973419661044258762294239133695057223696044543999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1112042585352901787805216913792196597179530437915056467670287106826449375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P02AtanDown ^ 2)) * q11EdgeS002G006082P02AtanH3) = N3.frac (-1112042585352901787805216913792196597179530437915056467670287106826449375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1112042585352901787805216913792196597179530437915056467670287106826449375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218864802964655831462199083445881548482548688345228655639921661961653257893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082P02AtanDown ^ 2)) * q11EdgeS002G006082P02AtanH3)) = N3.frac (1218864802964655831462199083445881548482548688345228655639921661961653257893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218864802964655831462199083445881548482548688345228655639921661961653257893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218864802964655831462199083445881548482548688345228655639921661961653257893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082P02AtanDown ^ 2)) * q11EdgeS002G006082P02AtanH3)) = q11EdgeS002G006082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P02AtanDown ^ 2) 2 3 q11EdgeS002G006082P02AtanH3 q11EdgeS002G006082P02AtanH2 q11EdgeS002G006082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5fd8fbd3c561b700 : q11EdgeS002G006082P02AtanH1 = N3.frac (491530116678601016654550472451013960985542268287506925211568341193979634653352432467103639615082431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G006082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P02AtanH1_exact : hsum (-q11EdgeS002G006082P02AtanDown ^ 2) 1 5 = q11EdgeS002G006082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G006082P02AtanDown = N3.frac (87885969775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87885969775 : Int) * (87885969775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7723943683292213550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanDown) = N3.frac (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P02AtanDown ^ 2) = (q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanDown) := pow_two q11EdgeS002G006082P02AtanDown
  have hBridge8 : (q11EdgeS002G006082P02AtanDown ^ 2) = N3.frac (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P02AtanDown ^ 2)) = N3.frac (-7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P02AtanH1 = N3.frac (491530116678601016654550472451013960985542268287506925211568341193979634653352432467103639615082431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5fd8fbd3c561b700
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P02AtanH2 = N3.frac (1218864802964655831462199083445881548482548688345228655639921661961653257893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9ab77fac0fbf898f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7723943683292213550625 : Int) * (1218864802964655831462199083445881548482548688345228655639921661961653257893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1882888619129212378699541674152577487682476376879864646198270212953122001975534588200602467266625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P02AtanDown ^ 2)) * q11EdgeS002G006082P02AtanH2) = N3.frac (-1882888619129212378699541674152577487682476376879864646198270212953122001975534588200602467266625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1882888619129212378699541674152577487682476376879864646198270212953122001975534588200602467266625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491530116678601016654550472451013960985542268287506925211568341193979634653352432467103639615082431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082P02AtanDown ^ 2)) * q11EdgeS002G006082P02AtanH2)) = N3.frac (491530116678601016654550472451013960985542268287506925211568341193979634653352432467103639615082431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491530116678601016654550472451013960985542268287506925211568341193979634653352432467103639615082431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491530116678601016654550472451013960985542268287506925211568341193979634653352432467103639615082431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082P02AtanDown ^ 2)) * q11EdgeS002G006082P02AtanH2)) = q11EdgeS002G006082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P02AtanDown ^ 2) 1 4 q11EdgeS002G006082P02AtanH2 q11EdgeS002G006082P02AtanH1 q11EdgeS002G006082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_27345810dca386de : q11EdgeS002G006082P02AtanH0 = N3.frac (1785702614574360087607051918748160193146968844737262083518332978618235425666654404221901264155273599807592381158649446340193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G006082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P02AtanH0_exact : hsum (-q11EdgeS002G006082P02AtanDown ^ 2) 0 6 = q11EdgeS002G006082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G006082P02AtanDown = N3.frac (87885969775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87885969775 : Int) * (87885969775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7723943683292213550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanDown) = N3.frac (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P02AtanDown ^ 2) = (q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanDown) := pow_two q11EdgeS002G006082P02AtanDown
  have hBridge8 : (q11EdgeS002G006082P02AtanDown ^ 2) = N3.frac (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P02AtanDown ^ 2)) = N3.frac (-7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P02AtanH0 = N3.frac (1785702614574360087607051918748160193146968844737262083518332978618235425666654404221901264155273599807592381158649446340193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_27345810dca386de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P02AtanH1 = N3.frac (491530116678601016654550472451013960985542268287506925211568341193979634653352432467103639615082431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5fd8fbd3c561b700
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7723943683292213550625 : Int) * (491530116678601016654550472451013960985542268287506925211568341193979634653352432467103639615082431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-3796550939867565024500067449927035763517269693389810873313955464433376391016543656442965667861917377488517018464566569375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P02AtanDown ^ 2)) * q11EdgeS002G006082P02AtanH1) = N3.frac (-3796550939867565024500067449927035763517269693389810873313955464433376391016543656442965667861917377488517018464566569375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-3796550939867565024500067449927035763517269693389810873313955464433376391016543656442965667861917377488517018464566569375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1785702614574360087607051918748160193146968844737262083518332978618235425666654404221901264155273599807592381158649446340193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082P02AtanDown ^ 2)) * q11EdgeS002G006082P02AtanH1)) = N3.frac (1785702614574360087607051918748160193146968844737262083518332978618235425666654404221901264155273599807592381158649446340193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1785702614574360087607051918748160193146968844737262083518332978618235425666654404221901264155273599807592381158649446340193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1785702614574360087607051918748160193146968844737262083518332978618235425666654404221901264155273599807592381158649446340193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082P02AtanDown ^ 2)) * q11EdgeS002G006082P02AtanH1)) = q11EdgeS002G006082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P02AtanDown ^ 2) 0 5 q11EdgeS002G006082P02AtanH1 q11EdgeS002G006082P02AtanH0 q11EdgeS002G006082P02AtanH1_exact hBridge33
theorem q11EdgeS002G006082P02AtanP0_exact : (q11EdgeS002G006082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G006082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G006082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8fee088b08438913 : q11EdgeS002G006082P02AtanP1 = N3.frac (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G006082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P02AtanP1_exact : (q11EdgeS002G006082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G006082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G006082P02AtanP1 = N3.frac (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8fee088b08438913
  have hBridge2 : q11EdgeS002G006082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082P02AtanDown = N3.frac (87885969775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87885969775 : Int) * (87885969775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7723943683292213550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanDown) = N3.frac (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P02AtanDown ^ 2) = (q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanDown) := pow_two q11EdgeS002G006082P02AtanDown
  have hBridge10 : (q11EdgeS002G006082P02AtanDown ^ 2) = N3.frac (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7723943683292213550625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7723943683292213550625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P02AtanP0 * (q11EdgeS002G006082P02AtanDown ^ 2)) = N3.frac (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7723943683292213550625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7723943683292213550625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P02AtanP0 * (q11EdgeS002G006082P02AtanDown ^ 2)) = q11EdgeS002G006082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P02AtanDown ^ 2) 0 q11EdgeS002G006082P02AtanP0 q11EdgeS002G006082P02AtanP1 q11EdgeS002G006082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_258d44a0f2db15c9 : q11EdgeS002G006082P02AtanP2 = N3.frac (59659306022669686505959327662918869437890625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G006082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P02AtanP2_exact : (q11EdgeS002G006082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G006082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G006082P02AtanP2 = N3.frac (59659306022669686505959327662918869437890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_258d44a0f2db15c9
  have hBridge2 : q11EdgeS002G006082P02AtanP1 = N3.frac (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8fee088b08438913
  have hBridge3 : q11EdgeS002G006082P02AtanDown = N3.frac (87885969775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87885969775 : Int) * (87885969775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7723943683292213550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanDown) = N3.frac (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P02AtanDown ^ 2) = (q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanDown) := pow_two q11EdgeS002G006082P02AtanDown
  have hBridge10 : (q11EdgeS002G006082P02AtanDown ^ 2) = N3.frac (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7723943683292213550625 : Int) * (7723943683292213550625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (59659306022669686505959327662918869437890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P02AtanP1 * (q11EdgeS002G006082P02AtanDown ^ 2)) = N3.frac (59659306022669686505959327662918869437890625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59659306022669686505959327662918869437890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (59659306022669686505959327662918869437890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P02AtanP1 * (q11EdgeS002G006082P02AtanDown ^ 2)) = q11EdgeS002G006082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P02AtanDown ^ 2) 1 q11EdgeS002G006082P02AtanP1 q11EdgeS002G006082P02AtanP2 q11EdgeS002G006082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0621cdc72f885274 : q11EdgeS002G006082P02AtanP3 = N3.frac (460805119903396637524002646592391380294516359803428692441650390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G006082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P02AtanP3_exact : (q11EdgeS002G006082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G006082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G006082P02AtanP3 = N3.frac (460805119903396637524002646592391380294516359803428692441650390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0621cdc72f885274
  have hBridge2 : q11EdgeS002G006082P02AtanP2 = N3.frac (59659306022669686505959327662918869437890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_258d44a0f2db15c9
  have hBridge3 : q11EdgeS002G006082P02AtanDown = N3.frac (87885969775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87885969775 : Int) * (87885969775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7723943683292213550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanDown) = N3.frac (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P02AtanDown ^ 2) = (q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanDown) := pow_two q11EdgeS002G006082P02AtanDown
  have hBridge10 : (q11EdgeS002G006082P02AtanDown ^ 2) = N3.frac (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59659306022669686505959327662918869437890625 : Int) * (7723943683292213550625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (460805119903396637524002646592391380294516359803428692441650390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P02AtanP2 * (q11EdgeS002G006082P02AtanDown ^ 2)) = N3.frac (460805119903396637524002646592391380294516359803428692441650390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (460805119903396637524002646592391380294516359803428692441650390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (460805119903396637524002646592391380294516359803428692441650390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P02AtanP2 * (q11EdgeS002G006082P02AtanDown ^ 2)) = q11EdgeS002G006082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P02AtanDown ^ 2) 2 q11EdgeS002G006082P02AtanP2 q11EdgeS002G006082P02AtanP3 q11EdgeS002G006082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d8b38591ef178ef6 : q11EdgeS002G006082P02AtanP4 = N3.frac (3559232795106551528880111391471157799712140059189353454440945306029826933154449462890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G006082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P02AtanP4_exact : (q11EdgeS002G006082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G006082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G006082P02AtanP4 = N3.frac (3559232795106551528880111391471157799712140059189353454440945306029826933154449462890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d8b38591ef178ef6
  have hBridge2 : q11EdgeS002G006082P02AtanP3 = N3.frac (460805119903396637524002646592391380294516359803428692441650390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0621cdc72f885274
  have hBridge3 : q11EdgeS002G006082P02AtanDown = N3.frac (87885969775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87885969775 : Int) * (87885969775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7723943683292213550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanDown) = N3.frac (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P02AtanDown ^ 2) = (q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanDown) := pow_two q11EdgeS002G006082P02AtanDown
  have hBridge10 : (q11EdgeS002G006082P02AtanDown ^ 2) = N3.frac (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (460805119903396637524002646592391380294516359803428692441650390625 : Int) * (7723943683292213550625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3559232795106551528880111391471157799712140059189353454440945306029826933154449462890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P02AtanP3 * (q11EdgeS002G006082P02AtanDown ^ 2)) = N3.frac (3559232795106551528880111391471157799712140059189353454440945306029826933154449462890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3559232795106551528880111391471157799712140059189353454440945306029826933154449462890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3559232795106551528880111391471157799712140059189353454440945306029826933154449462890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P02AtanP3 * (q11EdgeS002G006082P02AtanDown ^ 2)) = q11EdgeS002G006082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P02AtanDown ^ 2) 3 q11EdgeS002G006082P02AtanP3 q11EdgeS002G006082P02AtanP4 q11EdgeS002G006082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_79f6cda1a367c99d : q11EdgeS002G006082P02AtanP5 = N3.frac (27491313665129738045966556993943568943430059791520399764896386425177881352177976142528102097740268707275390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G006082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P02AtanP5_exact : (q11EdgeS002G006082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G006082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G006082P02AtanP5 = N3.frac (27491313665129738045966556993943568943430059791520399764896386425177881352177976142528102097740268707275390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_79f6cda1a367c99d
  have hBridge2 : q11EdgeS002G006082P02AtanP4 = N3.frac (3559232795106551528880111391471157799712140059189353454440945306029826933154449462890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d8b38591ef178ef6
  have hBridge3 : q11EdgeS002G006082P02AtanDown = N3.frac (87885969775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87885969775 : Int) * (87885969775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7723943683292213550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanDown) = N3.frac (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P02AtanDown ^ 2) = (q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanDown) := pow_two q11EdgeS002G006082P02AtanDown
  have hBridge10 : (q11EdgeS002G006082P02AtanDown ^ 2) = N3.frac (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3559232795106551528880111391471157799712140059189353454440945306029826933154449462890625 : Int) * (7723943683292213550625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (27491313665129738045966556993943568943430059791520399764896386425177881352177976142528102097740268707275390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P02AtanP4 * (q11EdgeS002G006082P02AtanDown ^ 2)) = N3.frac (27491313665129738045966556993943568943430059791520399764896386425177881352177976142528102097740268707275390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27491313665129738045966556993943568943430059791520399764896386425177881352177976142528102097740268707275390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (27491313665129738045966556993943568943430059791520399764896386425177881352177976142528102097740268707275390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P02AtanP4 * (q11EdgeS002G006082P02AtanDown ^ 2)) = q11EdgeS002G006082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P02AtanDown ^ 2) 4 q11EdgeS002G006082P02AtanP4 q11EdgeS002G006082P02AtanP5 q11EdgeS002G006082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_216326310b8ac3df : q11EdgeS002G006082P02AtanP6 = N3.frac (212341358529183751933021294528317935678288271580870466267742352360699437134011856724939544333354674834105524267320692539215087890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G006082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P02AtanP6_exact : (q11EdgeS002G006082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G006082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G006082P02AtanP6 = N3.frac (212341358529183751933021294528317935678288271580870466267742352360699437134011856724939544333354674834105524267320692539215087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_216326310b8ac3df
  have hBridge2 : q11EdgeS002G006082P02AtanP5 = N3.frac (27491313665129738045966556993943568943430059791520399764896386425177881352177976142528102097740268707275390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_79f6cda1a367c99d
  have hBridge3 : q11EdgeS002G006082P02AtanDown = N3.frac (87885969775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87885969775 : Int) * (87885969775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7723943683292213550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanDown) = N3.frac (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P02AtanDown ^ 2) = (q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanDown) := pow_two q11EdgeS002G006082P02AtanDown
  have hBridge10 : (q11EdgeS002G006082P02AtanDown ^ 2) = N3.frac (7723943683292213550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27491313665129738045966556993943568943430059791520399764896386425177881352177976142528102097740268707275390625 : Int) * (7723943683292213550625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (212341358529183751933021294528317935678288271580870466267742352360699437134011856724939544333354674834105524267320692539215087890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P02AtanP5 * (q11EdgeS002G006082P02AtanDown ^ 2)) = N3.frac (212341358529183751933021294528317935678288271580870466267742352360699437134011856724939544333354674834105524267320692539215087890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (212341358529183751933021294528317935678288271580870466267742352360699437134011856724939544333354674834105524267320692539215087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (212341358529183751933021294528317935678288271580870466267742352360699437134011856724939544333354674834105524267320692539215087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P02AtanP5 * (q11EdgeS002G006082P02AtanDown ^ 2)) = q11EdgeS002G006082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P02AtanDown ^ 2) 5 q11EdgeS002G006082P02AtanP5 q11EdgeS002G006082P02AtanP6 q11EdgeS002G006082P02AtanP5_exact hBridge19
def q11EdgeS002G006082P02AtanSeries : QI := ⟨((2466446441308811851935233880980529027041151324126366111136863079563042466104448007909018359848076507343221555226450054158441654879866667772036384568041809926725 : Rat) / (9009 * 2 ^ 520)), ((2466446441336961549916168357091451276442097030487300816642035416876480114542264746829298557839969507884573383499955814640539863875242719250881271830402799216059 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G006082P02AtanShifted : QI := ⟨((2466446441308811851935233880980529027041151324126366111136863079563042466104448007909018359848076507343221555226450054158441654879866667772036384568041809926725 : Rat) / (9009 * 2 ^ 520)), ((2466446441336961549916168357091451276442097030487300816642035416876480114542264746829298557839969507884573383499955814640539863875242719250881271830402799216059 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G006082P02AtanPositive : QI := ⟨((4397055933302633906151819491078731997328221974765364344414276415354695539053963727316107237109255280595818891095647220421606174066978966149932595995148991405900829924212405557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4397055933305318470564465487307065843106365434763327809555679918187195543299807952453797456448622833255357367827930180426085998626065830535917585851590928604501856321172343499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G006082P02AtanValue : QI := ⟨((409852328199 : Rat) / 274877906944), ((819704656399 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_4f299a019899a9ba : q11EdgeS002G006082P02AtanSeries.lo = N3.frac (2466446441308811851935233880980529027041151324126366111136863079563042466104448007909018359848076507343221555226450054158441654879866667772036384568041809926725) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e444713e042372a : q11EdgeS002G006082P02AtanSeries.hi = N3.frac (2466446441336961549916168357091451276442097030487300816642035416876480114542264746829298557839969507884573383499955814640539863875242719250881271830402799216059) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P02AtanSeries_exact : atser q11EdgeS002G006082P02AtanRatio = q11EdgeS002G006082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G006082P02AtanRatio q11EdgeS002G006082P02AtanDown q11EdgeS002G006082P02AtanUp q11EdgeS002G006082P02AtanH0 q11EdgeS002G006082P02AtanP6 q11EdgeS002G006082P02AtanSeries
    q11EdgeS002G006082P02AtanDown_exact q11EdgeS002G006082P02AtanUp_exact q11EdgeS002G006082P02AtanH0_exact q11EdgeS002G006082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P02AtanDown = N3.frac (87885969775) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G006082P02AtanUp = N3.frac (5492873111) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G006082P02AtanH0 = N3.frac (1785702614574360087607051918748160193146968844737262083518332978618235425666654404221901264155273599807592381158649446340193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_27345810dca386de
  have hBridge7 : q11EdgeS002G006082P02AtanP6 = N3.frac (212341358529183751933021294528317935678288271580870466267742352360699437134011856724939544333354674834105524267320692539215087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_216326310b8ac3df
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (87885969775 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87885969775 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G006082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (87885969775 : Int) * (1785702614574360087607051918748160193146968844737262083518332978618235425666654404221901264155273599807592381158649446340193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (156938206011620685149399717007956562571772666021445683288345737817227959883973848194816646894584666499545509826029344720874686365666575 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanH0) = N3.frac (156938206011620685149399717007956562571772666021445683288345737817227959883973848194816646894584666499545509826029344720874686365666575) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (87885969775 : Int) * (212341358529183751933021294528317935678288271580870466267742352360699437134011856724939544333354674834105524267320692539215087890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (18661826217678281677806607315347122976612437159893373266596961437059830629819278664619667281983481476825151244918275404733525216579437255859375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanP6) = N3.frac (18661826217678281677806607315347122976612437159893373266596961437059830629819278664619667281983481476825151244918275404733525216579437255859375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (18661826217678281677806607315347122976612437159893373266596961437059830629819278664619667281983481476825151244918275404733525216579437255859375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (18661826217678281677806607315347122976612437159893373266596961437059830629819278664619667281983481476825151244918275404733525216579437255859375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanP6) / (13 : Rat)) = N3.frac (18661826217678281677806607315347122976612437159893373266596961437059830629819278664619667281983481476825151244918275404733525216579437255859375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((156938206011620685149399717007956562571772666021445683288345737817227959883973848194816646894584666499545509826029344720874686365666575 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (18661826217678281677806607315347122976612437159893373266596961437059830629819278664619667281983481476825151244918275404733525216579437255859375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2466446441308811851935233880980529027041151324126366111136863079563042466104448007909018359848076507343221555226450054158441654879866667772036384568041809926725 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanH0) - ((q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanP6) / (13 : Rat))) = N3.frac (2466446441308811851935233880980529027041151324126366111136863079563042466104448007909018359848076507343221555226450054158441654879866667772036384568041809926725) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((156938206011620685149399717007956562571772666021445683288345737817227959883973848194816646894584666499545509826029344720874686365666575 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (18661826217678281677806607315347122976612437159893373266596961437059830629819278664619667281983481476825151244918275404733525216579437255859375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2466446441308837717226371583078934466998890395238811695974766691778389969492999772834271289368305670202074384331776933818067111609577628437986563668078431020475 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanH0) + ((q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanP6) / (13 : Rat))) = N3.frac (2466446441308837717226371583078934466998890395238811695974766691778389969492999772834271289368305670202074384331776933818067111609577628437986563668078431020475) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5492873111 : Int) * 1099511627776 - (87885969775 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G006082P02AtanUp - q11EdgeS002G006082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2466446441308837717226371583078934466998890395238811695974766691778389969492999772834271289368305670202074384331776933818067111609577628437986563668078431020475 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2466446441336961549916168357091451276442097030487300816642035416876480114542264746829298557839969507884573383499955814640539863875242719250881271830402799216059 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanH0) + ((q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G006082P02AtanUp - q11EdgeS002G006082P02AtanDown)) = N3.frac (2466446441336961549916168357091451276442097030487300816642035416876480114542264746829298557839969507884573383499955814640539863875242719250881271830402799216059) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G006082P02AtanSeries.lo = N3.frac (2466446441308811851935233880980529027041151324126366111136863079563042466104448007909018359848076507343221555226450054158441654879866667772036384568041809926725) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f299a019899a9ba
  have hBridge52 : q11EdgeS002G006082P02AtanSeries.hi = N3.frac (2466446441336961549916168357091451276442097030487300816642035416876480114542264746829298557839969507884573383499955814640539863875242719250881271830402799216059) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e444713e042372a
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2466446441308811851935233880980529027041151324126366111136863079563042466104448007909018359848076507343221555226450054158441654879866667772036384568041809926725 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2466446441308811851935233880980529027041151324126366111136863079563042466104448007909018359848076507343221555226450054158441654879866667772036384568041809926725 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanH0) - ((q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanP6) / (13 : Rat))) = q11EdgeS002G006082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2466446441336961549916168357091451276442097030487300816642035416876480114542264746829298557839969507884573383499955814640539863875242719250881271830402799216059 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2466446441336961549916168357091451276442097030487300816642035416876480114542264746829298557839969507884573383499955814640539863875242719250881271830402799216059 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanH0) + ((q11EdgeS002G006082P02AtanDown * q11EdgeS002G006082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G006082P02AtanUp - q11EdgeS002G006082P02AtanDown)) = q11EdgeS002G006082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d16e810674d1ca2b : q11EdgeS002G006082P02AtanShifted.lo = N3.frac (2466446441308811851935233880980529027041151324126366111136863079563042466104448007909018359848076507343221555226450054158441654879866667772036384568041809926725) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19475f937a92b303 : q11EdgeS002G006082P02AtanShifted.hi = N3.frac (2466446441336961549916168357091451276442097030487300816642035416876480114542264746829298557839969507884573383499955814640539863875242719250881271830402799216059) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P02AtanShifted_exact : atanS q11EdgeS002G006082P02AtanReduced = q11EdgeS002G006082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G006082P02AtanReduced q11EdgeS002G006082P02AtanRatio q11EdgeS002G006082P02AtanIndex q11EdgeS002G006082P02AtanSeries q11EdgeS002G006082P02AtanShifted
    q11EdgeS002G006082P02AtanIndex_exact q11EdgeS002G006082P02AtanRatio_exact q11EdgeS002G006082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P02AtanSeries.lo = N3.frac (2466446441308811851935233880980529027041151324126366111136863079563042466104448007909018359848076507343221555226450054158441654879866667772036384568041809926725) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f299a019899a9ba
  have hBridge5 : q11EdgeS002G006082P02AtanSeries.hi = N3.frac (2466446441336961549916168357091451276442097030487300816642035416876480114542264746829298557839969507884573383499955814640539863875242719250881271830402799216059) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e444713e042372a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2466446441308811851935233880980529027041151324126366111136863079563042466104448007909018359848076507343221555226450054158441654879866667772036384568041809926725 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2466446441308811851935233880980529027041151324126366111136863079563042466104448007909018359848076507343221555226450054158441654879866667772036384568041809926725 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G006082P02AtanSeries.lo) = N3.frac (2466446441308811851935233880980529027041151324126366111136863079563042466104448007909018359848076507343221555226450054158441654879866667772036384568041809926725) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2466446441336961549916168357091451276442097030487300816642035416876480114542264746829298557839969507884573383499955814640539863875242719250881271830402799216059 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2466446441336961549916168357091451276442097030487300816642035416876480114542264746829298557839969507884573383499955814640539863875242719250881271830402799216059 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G006082P02AtanSeries.hi) = N3.frac (2466446441336961549916168357091451276442097030487300816642035416876480114542264746829298557839969507884573383499955814640539863875242719250881271830402799216059) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G006082P02AtanShifted.lo = N3.frac (2466446441308811851935233880980529027041151324126366111136863079563042466104448007909018359848076507343221555226450054158441654879866667772036384568041809926725) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d16e810674d1ca2b
  have hBridge17 : q11EdgeS002G006082P02AtanShifted.hi = N3.frac (2466446441336961549916168357091451276442097030487300816642035416876480114542264746829298557839969507884573383499955814640539863875242719250881271830402799216059) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19475f937a92b303
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (2466446441308811851935233880980529027041151324126366111136863079563042466104448007909018359848076507343221555226450054158441654879866667772036384568041809926725 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2466446441308811851935233880980529027041151324126366111136863079563042466104448007909018359848076507343221555226450054158441654879866667772036384568041809926725 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G006082P02AtanSeries.lo) = q11EdgeS002G006082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (2466446441336961549916168357091451276442097030487300816642035416876480114542264746829298557839969507884573383499955814640539863875242719250881271830402799216059 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2466446441336961549916168357091451276442097030487300816642035416876480114542264746829298557839969507884573383499955814640539863875242719250881271830402799216059 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G006082P02AtanSeries.hi) = q11EdgeS002G006082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G006082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cd4adae092b495bb : q11EdgeS002G006082P02AtanPositive.lo = N3.frac (4397055933302633906151819491078731997328221974765364344414276415354695539053963727316107237109255280595818891095647220421606174066978966149932595995148991405900829924212405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73798fb3113867af : q11EdgeS002G006082P02AtanPositive.hi = N3.frac (4397055933305318470564465487307065843106365434763327809555679918187195543299807952453797456448622833255357367827930180426085998626065830535917585851590928604501856321172343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P02AtanPositive_exact : atanP q11EdgeS002G006082P02AtanMagnitude = q11EdgeS002G006082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G006082P02AtanMagnitude q11EdgeS002G006082P02AtanReduced q11EdgeS002G006082P02AtanShifted q11EdgeS002G006082P02AtanPositive
    q11EdgeS002G006082P02AtanReduced_exact q11EdgeS002G006082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P02AtanMagnitude = N3.frac (2379412063475614356469) (190190745975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt7 : (1 : Int) * 190190745975000000000 < (2379412063475614356469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2189221317500614356468 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G006082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G006082P02AtanShifted.lo = N3.frac (2466446441308811851935233880980529027041151324126366111136863079563042466104448007909018359848076507343221555226450054158441654879866667772036384568041809926725) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d16e810674d1ca2b
  have hBridge24 : q11EdgeS002G006082P02AtanShifted.hi = N3.frac (2466446441336961549916168357091451276442097030487300816642035416876480114542264746829298557839969507884573383499955814640539863875242719250881271830402799216059) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19475f937a92b303
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2466446441336961549916168357091451276442097030487300816642035416876480114542264746829298557839969507884573383499955814640539863875242719250881271830402799216059 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4397055933302633906151819491078731997328221974765364344414276415354695539053963727316107237109255280595818891095647220421606174066978966149932595995148991405900829924212405557 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082P02AtanShifted.hi) = N3.frac (4397055933302633906151819491078731997328221974765364344414276415354695539053963727316107237109255280595818891095647220421606174066978966149932595995148991405900829924212405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2466446441308811851935233880980529027041151324126366111136863079563042466104448007909018359848076507343221555226450054158441654879866667772036384568041809926725 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4397055933305318470564465487307065843106365434763327809555679918187195543299807952453797456448622833255357367827930180426085998626065830535917585851590928604501856321172343499 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082P02AtanShifted.lo) = N3.frac (4397055933305318470564465487307065843106365434763327809555679918187195543299807952453797456448622833255357367827930180426085998626065830535917585851590928604501856321172343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G006082P02AtanPositive.lo = N3.frac (4397055933302633906151819491078731997328221974765364344414276415354695539053963727316107237109255280595818891095647220421606174066978966149932595995148991405900829924212405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd4adae092b495bb
  have hBridge46 : q11EdgeS002G006082P02AtanPositive.hi = N3.frac (4397055933305318470564465487307065843106365434763327809555679918187195543299807952453797456448622833255357367827930180426085998626065830535917585851590928604501856321172343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73798fb3113867af
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4397055933302633906151819491078731997328221974765364344414276415354695539053963727316107237109255280595818891095647220421606174066978966149932595995148991405900829924212405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4397055933302633906151819491078731997328221974765364344414276415354695539053963727316107237109255280595818891095647220421606174066978966149932595995148991405900829924212405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082P02AtanShifted.hi) = q11EdgeS002G006082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4397055933305318470564465487307065843106365434763327809555679918187195543299807952453797456448622833255357367827930180426085998626065830535917585851590928604501856321172343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4397055933305318470564465487307065843106365434763327809555679918187195543299807952453797456448622833255357367827930180426085998626065830535917585851590928604501856321172343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082P02AtanShifted.lo) = q11EdgeS002G006082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G006082P02AtanValue_exact : atanI q11EdgeS002G006082P02AtanArgument = q11EdgeS002G006082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G006082P02AtanArgument q11EdgeS002G006082P02AtanMagnitude q11EdgeS002G006082P02AtanPositive q11EdgeS002G006082P02AtanValue
    q11EdgeS002G006082P02AtanMagnitude_exact q11EdgeS002G006082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P02AtanArgument = N3.frac (2379412063475614356469) (190190745975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (190190745975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190190745974999999999 rfl
  have hInt7 : (0 : Int) * 190190745975000000000 ≤ (2379412063475614356469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2379412063475614356469 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G006082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082P02AtanPositive.lo = N3.frac (4397055933302633906151819491078731997328221974765364344414276415354695539053963727316107237109255280595818891095647220421606174066978966149932595995148991405900829924212405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd4adae092b495bb
  have hBridge10 : q11EdgeS002G006082P02AtanPositive.hi = N3.frac (4397055933305318470564465487307065843106365434763327809555679918187195543299807952453797456448622833255357367827930180426085998626065830535917585851590928604501856321172343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73798fb3113867af
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1639409312796 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4397055933302633906151819491078731997328221974765364344414276415354695539053963727316107237109255280595818891095647220421606174066978966149932595995148991405900829924212405557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1889217597942915408891902159895589678620369985202099615873075877251725858516268618976716526557515536102140959187544344354497777647247552922205681769480075200112748749737951232 rfl
  have hInt13 : (4397055933302633906151819491078731997328221974765364344414276415354695539053963727316107237109255280595818891095647220421606174066978966149932595995148991405900829924212405557 : Int) * 1099511627776 < ((1639409312796 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1059780000710718801802980437976394397611602834078097452972421316266081078664702687517621499618891519075092854542974523617706048774940597679537988735788763199887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G006082P02AtanPositive.lo) = N3.frac (1639409312796) 1099511627776 := root129_rdn_cert (1639409312796 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1639409312798 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4397055933305318470564465487307065843106365434763327809555679918187195543299807952453797456448622833255357367827930180426085998626065830535917585851590928604501856321172343499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1891929786507201870461522905904266667997948368523901959617885027609014185806488107144871683427656965740845868610141629494793704439178360479784940128791160505878453218101428223 rfl
  have hInt17 : (4397055933305318470564465487307065843106365434763327809555679918187195543299807952453797456448622833255357367827930180426085998626065830535917585851590928604501856321172343499 : Int) * 1099511627776 ≤ (1639409312798 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1057067812146432340233359691967717408234024450756295109227612165908792751374483199349466342748750089436387945120377238477410121983009790121958730376477677894121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G006082P02AtanPositive.hi) = N3.frac (1639409312798) 1099511627776 := root129_rup_cert (1639409312798 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G006082P02AtanValue.lo = N3.frac (409852328199) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G006082P02AtanValue.hi = N3.frac (819704656399) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1639409312796 : Int) * 274877906944 = (409852328199 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G006082P02AtanPositive.lo) = q11EdgeS002G006082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1639409312798 : Int) * 549755813888 = (819704656399 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G006082P02AtanPositive.hi) = q11EdgeS002G006082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G006082P02 : EV := ⟨⟨((-31038756681 : Rat) / 68719476736), ((-496620106893 : Rat) / 1099511627776)⟩, ⟨((1412849158671 : Rat) / 2199023255552), ((1412849158673 : Rat) / 2199023255552)⟩, ⟨((409852328199 : Rat) / 274877906944), ((819704656399 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G006082P02AtU_exact : edge q11EdgeS002G006082P02U q11EdgeS002G006082Y = q11EdgeS002G006082P02 := by
  refine q11Edge082_exact q11EdgeS002G006082P02U q11EdgeS002G006082Y q11EdgeS002G006082P02LogArgument q11EdgeS002G006082P02AtanArgument q11EdgeS002G006082P02LogValue q11EdgeS002G006082P02AtanValue q11EdgeS002G006082P02
    q11EdgeS002G006082P02LogArgument_exact q11EdgeS002G006082P02AtanArgument_exact q11EdgeS002G006082P02LogValue_exact q11EdgeS002G006082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P02U = N3.frac (2379412063475614356469) (1255518204436151405000) := rfl
  have hBridge5 : q11EdgeS002G006082Y = N3.frac (38038149195000000) (251103640887230281) := rfl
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
  have hInt17 : 0 < (1255518204436151405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255518204436151404999 rfl
  have hInt18 : (0 : Int) * 1255518204436151405000 ≤ (2379412063475614356469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2379412063475614356469 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G006082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251103640887230281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251103640887230280 rfl
  have hInt22 : (0 : Int) * 251103640887230281 ≤ (38038149195000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38038149195000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G006082P02LogValue.lo = N3.frac (1412849158671) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G006082P02LogValue.hi = N3.frac (1412849158673) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1412849158671 : Int) * (2199023255552 : Int) = (1412849158671 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P02LogValue.lo) = N3.frac (1412849158671) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1412849158673 : Int) * (2199023255552 : Int) = (1412849158673 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P02LogValue.hi) = N3.frac (1412849158673) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G006082P02AtanValue.lo = N3.frac (409852328199) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G006082P02AtanValue.hi = N3.frac (819704656399) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1412849158671 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-786174096881 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P02LogValue.lo) - (1 : Rat)) = N3.frac (-786174096881) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2760913729323987151144678850560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2379412063475614356469 : Int) * (-786174096881 : Int) * (2760913729323987151144678850560000 : Int) = (-1870632130110697762663654075073189 : Int) * 1255518204436151405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P02LogValue.lo) - (1 : Rat))) = N3.frac (-1870632130110697762663654075073189) (2760913729323987151144678850560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1078481925517182480915890176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38038149195000000 : Int) * (409852328199 : Int) * (1078481925517182480915890176 : Int) = (243594125124244807028203125 : Int) * 251103640887230281 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G006082Y * q11EdgeS002G006082P02AtanValue.lo) = N3.frac (243594125124244807028203125) (1078481925517182480915890176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2760913729323987151144678850560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1078481925517182480915890176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2760913729323987151144678850560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1870632130110697762663654075073189 : Int) * 1078481925517182480915890176 + (243594125124244807028203125 : Int) * 2760913729323987151144678850560000) * (2760913729323987151144678850560000 : Int) = (-1247031169792631056671454075073189 : Int) * 2760913729323987151144678850560000 * 1078481925517182480915890176 := rfl
  have hBridge57 : ((q11EdgeS002G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P02AtanValue.lo)) = N3.frac (-1247031169792631056671454075073189) (2760913729323987151144678850560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1412849158673 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-786174096879 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P02LogValue.hi) - (1 : Rat)) = N3.frac (-786174096879) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2760913729323987151144678850560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2379412063475614356469 : Int) * (-786174096879 : Int) * (2760913729323987151144678850560000 : Int) = (-1870632130105938938536702846360251 : Int) * 1255518204436151405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1870632130105938938536702846360251) (2760913729323987151144678850560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2156963851034364961831780352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38038149195000000 : Int) * (819704656399 : Int) * (2156963851034364961831780352 : Int) = (487188250249083960137578125 : Int) * 251103640887230281 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G006082Y * q11EdgeS002G006082P02AtanValue.hi) = N3.frac (487188250249083960137578125) (2156963851034364961831780352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2760913729323987151144678850560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2156963851034364961831780352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2760913729323987151144678850560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1870632130105938938536702846360251 : Int) * 2156963851034364961831780352 + (487188250249083960137578125 : Int) * 2760913729323987151144678850560000) * (2760913729323987151144678850560000 : Int) = (-1247031169787111469560602846360251 : Int) * 2760913729323987151144678850560000 * 2156963851034364961831780352 := rfl
  have hBridge77 : ((q11EdgeS002G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P02AtanValue.hi)) = N3.frac (-1247031169787111469560602846360251) (2760913729323987151144678850560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2760913729323987151144678850560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-496620106896 : Int) * 2760913729323987151144678850560000 ≤ (-1247031169792631056671454075073189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1407295327759545010147065736462336 rfl
  have hInt80 : (-1247031169792631056671454075073189 : Int) * 1099511627776 < ((-496620106896 : Int)+1) * 2760913729323987151144678850560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1353618401564442140997613114097663 rfl
  have hBridge81 : (rdn ((q11EdgeS002G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P02AtanValue.lo))) = N3.frac (-496620106896) 1099511627776 := root129_rdn_cert (-496620106896 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2760913729323987151144678850560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-496620106893 : Int)-1) * 2760913729323987151144678850560000 < (-1247031169787111469560602846360251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1954318078015034142989837846708223 rfl
  have hInt84 : (-1247031169787111469560602846360251 : Int) * 1099511627776 ≤ (-496620106893 : Int) * 2760913729323987151144678850560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 806595651308953008154841003851776 rfl
  have hBridge85 : (rup ((q11EdgeS002G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P02AtanValue.hi))) = N3.frac (-496620106893) 1099511627776 := root129_rup_cert (-496620106893 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G006082P02.g.lo = N3.frac (-31038756681) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-496620106896 : Int) * 68719476736 = (-31038756681 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P02AtanValue.lo))) = q11EdgeS002G006082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G006082P02.g.hi = N3.frac (-496620106893) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-496620106893 : Int) * 1099511627776 = (-496620106893 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P02AtanValue.hi))) = q11EdgeS002G006082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G006082P02.l.lo = N3.frac (1412849158671) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1412849158671 : Int) * 2199023255552 = (1412849158671 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P02LogValue.lo) = q11EdgeS002G006082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G006082P02.l.hi = N3.frac (1412849158673) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1412849158673 : Int) * 2199023255552 = (1412849158673 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P02LogValue.hi) = q11EdgeS002G006082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G006082P02.a.lo = N3.frac (409852328199) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (409852328199 : Int) * 274877906944 = (409852328199 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G006082P02AtanValue.lo = q11EdgeS002G006082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G006082P02.a.hi = N3.frac (819704656399) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (819704656399 : Int) * 549755813888 = (819704656399 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G006082P02AtanValue.hi = q11EdgeS002G006082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G006082P02_exact : edge (q11EdgeS002G006082X - pinnedEdge 2) q11EdgeS002G006082Y = q11EdgeS002G006082P02 := by
  rw [q11EdgeS002G006082P02U_exact]
  exact q11EdgeS002G006082P02AtU_exact

end Li2Lean.P0.Q11Data
end
