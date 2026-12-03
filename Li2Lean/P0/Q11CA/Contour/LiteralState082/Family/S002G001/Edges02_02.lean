/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G001.Coordinates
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
def q11EdgeS002G001082P02U : Rat := ((9519263667171006765581 : Rat) / 5019588331019675845000)
def q11EdgeS002G001082P02LogArgument : Rat := ((91129996598623414363664542204928475086267561 : Rat) / 25196267012908894844929516528876464025000000)
def q11EdgeS002G001082P02AtanArgument : Rat := ((9519263667171006765581 : Rat) / 716669961350000000000)
theorem q11EdgeS002G001082P02U_exact : q11EdgeS002G001082X - pinnedEdge 2 = q11EdgeS002G001082P02U := by
  have hBridge1 : q11EdgeS002G001082X = N3.frac (12029057832680844688081) (5019588331019675845000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029057832680844688081 : Int) * 32 - (16 : Int) * 5019588331019675845000) * (5019588331019675845000 : Int) = (9519263667171006765581 : Int) * 5019588331019675845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G001082X - pinnedEdge 2) = N3.frac (9519263667171006765581) (5019588331019675845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G001082P02U = N3.frac (9519263667171006765581) (5019588331019675845000) := rfl
  have hInt9 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9519263667171006765581 : Int) * 5019588331019675845000 = (9519263667171006765581 : Int) * 5019588331019675845000 := rfl
  have hBridge12 : (q11EdgeS002G001082X - pinnedEdge 2) = q11EdgeS002G001082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G001082P02LogArgument_exact : q11EdgeS002G001082P02U ^ 2 + q11EdgeS002G001082Y ^ 2 = q11EdgeS002G001082P02LogArgument := by
  have hBridge1 : q11EdgeS002G001082P02U = N3.frac (9519263667171006765581) (5019588331019675845000) := rfl
  have hInt2 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9519263667171006765581 : Int) * (9519263667171006765581 : Int) * (25196267012908894844929516528876464025000000 : Int) = (90616380765122003869842042204928475086267561 : Int) * 5019588331019675845000 * 5019588331019675845000 := rfl
  have hBridge6 : (q11EdgeS002G001082P02U * q11EdgeS002G001082P02U) = N3.frac (90616380765122003869842042204928475086267561) (25196267012908894844929516528876464025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P02U ^ 2) = (q11EdgeS002G001082P02U * q11EdgeS002G001082P02U) := pow_two q11EdgeS002G001082P02U
  have hBridge8 : (q11EdgeS002G001082P02U ^ 2) = N3.frac (90616380765122003869842042204928475086267561) (25196267012908894844929516528876464025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
  have hInt10 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1007850680516355793797180661155058561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (143333992270000000 : Int) * (143333992270000000 : Int) * (1007850680516355793797180661155058561 : Int) = (20544633340056419752900000000000000 : Int) * 1003917666203935169 * 1003917666203935169 := rfl
  have hBridge14 : (q11EdgeS002G001082Y * q11EdgeS002G001082Y) = N3.frac (20544633340056419752900000000000000) (1007850680516355793797180661155058561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G001082Y ^ 2) = (q11EdgeS002G001082Y * q11EdgeS002G001082Y) := pow_two q11EdgeS002G001082Y
  have hBridge16 : (q11EdgeS002G001082Y ^ 2) = N3.frac (20544633340056419752900000000000000) (1007850680516355793797180661155058561) := hBridge15.trans hBridge14
  have hInt17 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1007850680516355793797180661155058561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((90616380765122003869842042204928475086267561 : Int) * 1007850680516355793797180661155058561 + (20544633340056419752900000000000000 : Int) * 25196267012908894844929516528876464025000000) * (25196267012908894844929516528876464025000000 : Int) = (91129996598623414363664542204928475086267561 : Int) * 25196267012908894844929516528876464025000000 * 1007850680516355793797180661155058561 := rfl
  have hBridge21 : ((q11EdgeS002G001082P02U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = N3.frac (91129996598623414363664542204928475086267561) (25196267012908894844929516528876464025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G001082P02LogArgument = N3.frac (91129996598623414363664542204928475086267561) (25196267012908894844929516528876464025000000) := rfl
  have hInt23 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91129996598623414363664542204928475086267561 : Int) * 25196267012908894844929516528876464025000000 = (91129996598623414363664542204928475086267561 : Int) * 25196267012908894844929516528876464025000000 := rfl
  have hBridge26 : ((q11EdgeS002G001082P02U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = q11EdgeS002G001082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G001082P02AtanArgument_exact : q11EdgeS002G001082P02U / q11EdgeS002G001082Y = q11EdgeS002G001082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G001082P02U = N3.frac (9519263667171006765581) (5019588331019675845000) := rfl
  have hBridge2 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (143333992270000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9519263667171006765581 : Int) * 1003917666203935169 * (716669961350000000000 : Int) = (9519263667171006765581 : Int) * 5019588331019675845000 * (143333992270000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G001082P02U / q11EdgeS002G001082Y) = N3.frac (9519263667171006765581) (716669961350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G001082P02AtanArgument = N3.frac (9519263667171006765581) (716669961350000000000) := rfl
  have hInt10 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9519263667171006765581 : Int) * 716669961350000000000 = (9519263667171006765581 : Int) * 716669961350000000000 := rfl
  have hBridge13 : (q11EdgeS002G001082P02U / q11EdgeS002G001082Y) = q11EdgeS002G001082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G001082P02LogK : Int := 2
def q11EdgeS002G001082P02LogDown : Rat := ((994179920065 : Rat) / 1099511627776)
def q11EdgeS002G001082P02LogUp : Rat := ((497089960033 : Rat) / 549755813888)
def q11EdgeS002G001082P02LogY : Rat := ((-105331707711 : Rat) / 2093691547841)
theorem q11EdgeS002G001082P02LogK_exact : logRed q11EdgeS002G001082P02LogArgument = q11EdgeS002G001082P02LogK := by
  have hBridge1 : q11EdgeS002G001082P02LogArgument = N3.frac (91129996598623414363664542204928475086267561) (25196267012908894844929516528876464025000000) := rfl
  have hInt2 : (25196267012908894844929516528876464025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11447281702279825854113990747507567809230041 : Int) * 91129996598623414363664542204928475086267561 + (-41402591187725661218687670645430051065819837 : Int) * 25196267012908894844929516528876464025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G001082P02LogArgument.num = (91129996598623414363664542204928475086267561 : Int) ∧ q11EdgeS002G001082P02LogArgument.den = (25196267012908894844929516528876464025000000 : Nat) := N3.canonical hInt2 (11447281702279825854113990747507567809230041) (-41402591187725661218687670645430051065819837) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 91129996598623414363664542204928475086267561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91129996598623414363664542204928475086267561 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91129996598623414363664542204928475086267561 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25196267012908894844929516528876464025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25196267012908894844929516528876464025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25196267012908894844929516528876464025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100785068051635579379718066115505856100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91129996598623414363664542204928475086267561 : Int) * 1 * (100785068051635579379718066115505856100000000 : Int) = (91129996598623414363664542204928475086267561 : Int) * 25196267012908894844929516528876464025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G001082P02LogArgument / pow2z (2 : Int)) = N3.frac (91129996598623414363664542204928475086267561) (100785068051635579379718066115505856100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100785068051635579379718066115505856100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100785068051635579379718066115505856099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (91129996598623414363664542204928475086267561 : Int) * 3 ≤ (4 : Int) * 100785068051635579379718066115505856100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129750282410672074427878637847237999141197317 rfl
  have hBridge42 : (q11EdgeS002G001082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100785068051635579379718066115505856100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100785068051635579379718066115505856099999999 rfl
  have hInt45 : (2 : Int) * 100785068051635579379718066115505856100000000 ≤ (91129996598623414363664542204928475086267561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71819853692599084331557494383773713058802683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G001082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G001082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G001082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91129996598623414363664542204928475086267561 : Int) - (Nat.log2 25196267012908894844929516528876464025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G001082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G001082P02LogDown_exact : rdn (q11EdgeS002G001082P02LogArgument / pow2z q11EdgeS002G001082P02LogK) = q11EdgeS002G001082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G001082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G001082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G001082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P02LogArgument = N3.frac (91129996598623414363664542204928475086267561) (25196267012908894844929516528876464025000000) := rfl
  have hInt10 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100785068051635579379718066115505856100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91129996598623414363664542204928475086267561 : Int) * 1 * (100785068051635579379718066115505856100000000 : Int) = (91129996598623414363664542204928475086267561 : Int) * 25196267012908894844929516528876464025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P02LogArgument / pow2z q11EdgeS002G001082P02LogK) = N3.frac (91129996598623414363664542204928475086267561) (100785068051635579379718066115505856100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100785068051635579379718066115505856100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (994179920065 : Int) * 100785068051635579379718066115505856100000000 ≤ (91129996598623414363664542204928475086267561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53128047581670775204762737218115372875374336 rfl
  have hInt18 : (91129996598623414363664542204928475086267561 : Int) * 1099511627776 < ((994179920065 : Int)+1) * 100785068051635579379718066115505856100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47657020469964804174955328897390483224625663 rfl
  have hBridge19 : (rdn (q11EdgeS002G001082P02LogArgument / pow2z q11EdgeS002G001082P02LogK)) = N3.frac (994179920065) 1099511627776 := root129_rdn_cert (994179920065 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G001082P02LogDown = N3.frac (994179920065) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (994179920065 : Int) * 1099511627776 = (994179920065 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G001082P02LogArgument / pow2z q11EdgeS002G001082P02LogK)) = q11EdgeS002G001082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G001082P02LogUp_exact : rup (q11EdgeS002G001082P02LogArgument / pow2z q11EdgeS002G001082P02LogK) = q11EdgeS002G001082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G001082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G001082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G001082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P02LogArgument = N3.frac (91129996598623414363664542204928475086267561) (25196267012908894844929516528876464025000000) := rfl
  have hInt10 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100785068051635579379718066115505856100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91129996598623414363664542204928475086267561 : Int) * 1 * (100785068051635579379718066115505856100000000 : Int) = (91129996598623414363664542204928475086267561 : Int) * 25196267012908894844929516528876464025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P02LogArgument / pow2z q11EdgeS002G001082P02LogK) = N3.frac (91129996598623414363664542204928475086267561) (100785068051635579379718066115505856100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100785068051635579379718066115505856100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((994179920066 : Int)-1) * 100785068051635579379718066115505856100000000 < (91129996598623414363664542204928475086267561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53128047581670775204762737218115372875374335 rfl
  have hInt18 : (91129996598623414363664542204928475086267561 : Int) * 1099511627776 ≤ (994179920066 : Int) * 100785068051635579379718066115505856100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47657020469964804174955328897390483224625664 rfl
  have hBridge19 : (rup (q11EdgeS002G001082P02LogArgument / pow2z q11EdgeS002G001082P02LogK)) = N3.frac (994179920066) 1099511627776 := root129_rup_cert (994179920066 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G001082P02LogUp = N3.frac (497089960033) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (994179920066 : Int) * 549755813888 = (497089960033 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G001082P02LogArgument / pow2z q11EdgeS002G001082P02LogK)) = q11EdgeS002G001082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G001082P02LogY_exact : logCoordinate q11EdgeS002G001082P02LogDown = q11EdgeS002G001082P02LogY := by
  have hBridge1 : q11EdgeS002G001082P02LogDown = N3.frac (994179920065) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((994179920065 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-105331707711 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G001082P02LogDown - (1 : Rat)) = N3.frac (-105331707711) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((994179920065 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2093691547841 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G001082P02LogDown + (1 : Rat)) = N3.frac (2093691547841) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-105331707711 : Int) * 1099511627776 * (2093691547841 : Int) = (-105331707711 : Int) * 1099511627776 * (2093691547841 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G001082P02LogDown - (1 : Rat)) / (q11EdgeS002G001082P02LogDown + (1 : Rat))) = N3.frac (-105331707711) (2093691547841) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G001082P02LogDown = ((q11EdgeS002G001082P02LogDown - (1 : Rat)) / (q11EdgeS002G001082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G001082P02LogDown = N3.frac (-105331707711) (2093691547841) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G001082P02LogY = N3.frac (-105331707711) (2093691547841) := rfl
  have hInt23 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-105331707711 : Int) * 2093691547841 = (-105331707711 : Int) * 2093691547841 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G001082P02LogDown = q11EdgeS002G001082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G001082P02LogH0 : Rat := ((623669535545390419310996861294221296522117312709187193755867000437674444862237165837636383200525525072227276751747758022306572 : Rat) / 623143009890172138720029058596228764007679986290970921859283101593526808365814676865031928020333904187306466214103719939504385)
def q11EdgeS002G001082P02LogH1 : Rat := ((142371329730457218714956085404790496307889601078141170668796914697142400195405505478312124707659822241 : Rat) / 426465184972881448428386240741787118524791168337042020924870361753824575305738570716694367140098266755)
def q11EdgeS002G001082P02LogH2 : Rat := ((6497598993600506182870773296620660288251045413302855114212162446300734985312 : Rat) / 32429251767496215507701345590118336206030396418383221714899182623115268150785)
def q11EdgeS002G001082P02LogH3 : Rat := ((211787022742252194397915187798137246332200897760311 : Rat) / 1479590466827715844867869398203183734506107388593997)
def q11EdgeS002G001082P02LogH4 : Rat := ((48318840190353106141109780 : Rat) / 433970885452583396784366819)
def q11EdgeS002G001082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082P02LogP1 : Rat := ((11094768649315536859521 : Rat) / 4383544297500842391761281)
def q11EdgeS002G001082P02LogP2 : Rat := ((123093891381834902114334579423974375288349441 : Rat) / 19215460608152153829452849327314074474105290760961)
def q11EdgeS002G001082P02LogP3 : Rat := ((1365698247025433819984946377369376953996634932518338860432775877761 : Rat) / 84231822772717442877146352182125548587091938749047329129608266553546151041)
def q11EdgeS002G001082P02LogP4 : Rat := ((15152106095522968787513032986954558949275699450263227682496708784386851142294150125012481 : Rat) / 369233926383447141496438303672542959761723955270166251883004642211103528403236857763371746441643521)
def q11EdgeS002G001082P02LogP5 : Rat := ((168109111679711081335615459871900634206607731211115113031450135666422139131598895270093512562164316805668681601 : Rat) / 1618553272442005555116958593756438348071896068288236160673462601541628073677440719129953059793075075811185626530139532310401)
def q11EdgeS002G001082P02LogP6 : Rat := ((1865131701928342855736556547123743812854364167953019947364538472812981789149471742717519528021946613707897804919567145291804014373121 : Rat) / 7094999967614480806538165336504157385472626565227533983112833252877481042702684655115230271220675126949464883508677505998308859209551144305585383681)
theorem q11EdgeS002G001082P02LogH6_exact : hsum (q11EdgeS002G001082P02LogY ^ 2) 6 0 = q11EdgeS002G001082P02LogH6 := by
  have hBridge1 : q11EdgeS002G001082P02LogY = N3.frac (-105331707711) (2093691547841) := rfl
  have hInt2 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105331707711 : Int) * (-105331707711 : Int) * (4383544297500842391761281 : Int) = (11094768649315536859521 : Int) * 2093691547841 * 2093691547841 := rfl
  have hBridge6 : (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogY) = N3.frac (11094768649315536859521) (4383544297500842391761281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P02LogY ^ 2) = (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogY) := pow_two q11EdgeS002G001082P02LogY
  have hBridge8 : (q11EdgeS002G001082P02LogY ^ 2) = N3.frac (11094768649315536859521) (4383544297500842391761281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G001082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G001082P02LogH5_exact : hsum (q11EdgeS002G001082P02LogY ^ 2) 5 1 = q11EdgeS002G001082P02LogH5 := by
  have hBridge1 : q11EdgeS002G001082P02LogY = N3.frac (-105331707711) (2093691547841) := rfl
  have hInt2 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105331707711 : Int) * (-105331707711 : Int) * (4383544297500842391761281 : Int) = (11094768649315536859521 : Int) * 2093691547841 * 2093691547841 := rfl
  have hBridge6 : (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogY) = N3.frac (11094768649315536859521) (4383544297500842391761281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P02LogY ^ 2) = (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogY) := pow_two q11EdgeS002G001082P02LogY
  have hBridge8 : (q11EdgeS002G001082P02LogY ^ 2) = N3.frac (11094768649315536859521) (4383544297500842391761281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11094768649315536859521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4383544297500842391761281 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G001082P02LogY ^ 2) * q11EdgeS002G001082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082P02LogY ^ 2) * q11EdgeS002G001082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082P02LogY ^ 2) * q11EdgeS002G001082P02LogH6)) = q11EdgeS002G001082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P02LogY ^ 2) 5 0 q11EdgeS002G001082P02LogH6 q11EdgeS002G001082P02LogH5 q11EdgeS002G001082P02LogH6_exact hBridge32
theorem q11EdgeS002G001082P02LogH4_exact : hsum (q11EdgeS002G001082P02LogY ^ 2) 4 2 = q11EdgeS002G001082P02LogH4 := by
  have hBridge1 : q11EdgeS002G001082P02LogY = N3.frac (-105331707711) (2093691547841) := rfl
  have hInt2 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105331707711 : Int) * (-105331707711 : Int) * (4383544297500842391761281 : Int) = (11094768649315536859521 : Int) * 2093691547841 * 2093691547841 := rfl
  have hBridge6 : (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogY) = N3.frac (11094768649315536859521) (4383544297500842391761281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P02LogY ^ 2) = (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogY) := pow_two q11EdgeS002G001082P02LogY
  have hBridge8 : (q11EdgeS002G001082P02LogY ^ 2) = N3.frac (11094768649315536859521) (4383544297500842391761281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P02LogH4 = N3.frac (48318840190353106141109780) (433970885452583396784366819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48218987272509266309374091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11094768649315536859521 : Int) * (1 : Int) * (48218987272509266309374091 : Int) = (11094768649315536859521 : Int) * 4383544297500842391761281 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G001082P02LogY ^ 2) * q11EdgeS002G001082P02LogH5) = N3.frac (11094768649315536859521) (48218987272509266309374091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48218987272509266309374091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (433970885452583396784366819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48218987272509266309374091 + (11094768649315536859521 : Int) * 9) * (433970885452583396784366819 : Int) = (48318840190353106141109780 : Int) * 9 * 48218987272509266309374091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082P02LogY ^ 2) * q11EdgeS002G001082P02LogH5)) = N3.frac (48318840190353106141109780) (433970885452583396784366819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (433970885452583396784366819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (433970885452583396784366819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48318840190353106141109780 : Int) * 433970885452583396784366819 = (48318840190353106141109780 : Int) * 433970885452583396784366819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082P02LogY ^ 2) * q11EdgeS002G001082P02LogH5)) = q11EdgeS002G001082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P02LogY ^ 2) 4 1 q11EdgeS002G001082P02LogH5 q11EdgeS002G001082P02LogH4 q11EdgeS002G001082P02LogH5_exact hBridge32
theorem q11EdgeS002G001082P02LogH3_exact : hsum (q11EdgeS002G001082P02LogY ^ 2) 3 3 = q11EdgeS002G001082P02LogH3 := by
  have hBridge1 : q11EdgeS002G001082P02LogY = N3.frac (-105331707711) (2093691547841) := rfl
  have hInt2 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105331707711 : Int) * (-105331707711 : Int) * (4383544297500842391761281 : Int) = (11094768649315536859521 : Int) * 2093691547841 * 2093691547841 := rfl
  have hBridge6 : (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogY) = N3.frac (11094768649315536859521) (4383544297500842391761281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P02LogY ^ 2) = (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogY) := pow_two q11EdgeS002G001082P02LogY
  have hBridge8 : (q11EdgeS002G001082P02LogY ^ 2) = N3.frac (11094768649315536859521) (4383544297500842391761281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P02LogH3 = N3.frac (211787022742252194397915187798137246332200897760311) (1479590466827715844867869398203183734506107388593997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P02LogH4 = N3.frac (48318840190353106141109780) (433970885452583396784366819) := rfl
  have hInt19 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (433970885452583396784366819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211370066689673692123981342600454819215158198370571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11094768649315536859521 : Int) * (48318840190353106141109780 : Int) * (211370066689673692123981342600454819215158198370571 : Int) = (59565150368357467704835028240346731006099912820 : Int) * 4383544297500842391761281 * 433970885452583396784366819 := rfl
  have hBridge23 : ((q11EdgeS002G001082P02LogY ^ 2) * q11EdgeS002G001082P02LogH4) = N3.frac (59565150368357467704835028240346731006099912820) (211370066689673692123981342600454819215158198370571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211370066689673692123981342600454819215158198370571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1479590466827715844867869398203183734506107388593997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 211370066689673692123981342600454819215158198370571 + (59565150368357467704835028240346731006099912820 : Int) * 7) * (1479590466827715844867869398203183734506107388593997 : Int) = (211787022742252194397915187798137246332200897760311 : Int) * 7 * 211370066689673692123981342600454819215158198370571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082P02LogY ^ 2) * q11EdgeS002G001082P02LogH4)) = N3.frac (211787022742252194397915187798137246332200897760311) (1479590466827715844867869398203183734506107388593997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1479590466827715844867869398203183734506107388593997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1479590466827715844867869398203183734506107388593997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (211787022742252194397915187798137246332200897760311 : Int) * 1479590466827715844867869398203183734506107388593997 = (211787022742252194397915187798137246332200897760311 : Int) * 1479590466827715844867869398203183734506107388593997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082P02LogY ^ 2) * q11EdgeS002G001082P02LogH4)) = q11EdgeS002G001082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P02LogY ^ 2) 3 2 q11EdgeS002G001082P02LogH4 q11EdgeS002G001082P02LogH3 q11EdgeS002G001082P02LogH4_exact hBridge32
theorem q11EdgeS002G001082P02LogH2_exact : hsum (q11EdgeS002G001082P02LogY ^ 2) 2 4 = q11EdgeS002G001082P02LogH2 := by
  have hBridge1 : q11EdgeS002G001082P02LogY = N3.frac (-105331707711) (2093691547841) := rfl
  have hInt2 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105331707711 : Int) * (-105331707711 : Int) * (4383544297500842391761281 : Int) = (11094768649315536859521 : Int) * 2093691547841 * 2093691547841 := rfl
  have hBridge6 : (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogY) = N3.frac (11094768649315536859521) (4383544297500842391761281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P02LogY ^ 2) = (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogY) := pow_two q11EdgeS002G001082P02LogY
  have hBridge8 : (q11EdgeS002G001082P02LogY ^ 2) = N3.frac (11094768649315536859521) (4383544297500842391761281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P02LogH2 = N3.frac (6497598993600506182870773296620660288251045413302855114212162446300734985312) (32429251767496215507701345590118336206030396418383221714899182623115268150785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P02LogH3 = N3.frac (211787022742252194397915187798137246332200897760311) (1479590466827715844867869398203183734506107388593997) := rfl
  have hInt19 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1479590466827715844867869398203183734506107388593997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6485850353499243101540269118023667241206079283676644342979836524623053630157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11094768649315536859521 : Int) * (211787022742252194397915187798137246332200897760311 : Int) * (6485850353499243101540269118023667241206079283676644342979836524623053630157 : Int) = (2349728020252616266100835719398609408993225925242154246465184335536271031 : Int) * 4383544297500842391761281 * 1479590466827715844867869398203183734506107388593997 := rfl
  have hBridge23 : ((q11EdgeS002G001082P02LogY ^ 2) * q11EdgeS002G001082P02LogH3) = N3.frac (2349728020252616266100835719398609408993225925242154246465184335536271031) (6485850353499243101540269118023667241206079283676644342979836524623053630157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6485850353499243101540269118023667241206079283676644342979836524623053630157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32429251767496215507701345590118336206030396418383221714899182623115268150785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6485850353499243101540269118023667241206079283676644342979836524623053630157 + (2349728020252616266100835719398609408993225925242154246465184335536271031 : Int) * 5) * (32429251767496215507701345590118336206030396418383221714899182623115268150785 : Int) = (6497598993600506182870773296620660288251045413302855114212162446300734985312 : Int) * 5 * 6485850353499243101540269118023667241206079283676644342979836524623053630157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082P02LogY ^ 2) * q11EdgeS002G001082P02LogH3)) = N3.frac (6497598993600506182870773296620660288251045413302855114212162446300734985312) (32429251767496215507701345590118336206030396418383221714899182623115268150785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32429251767496215507701345590118336206030396418383221714899182623115268150785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32429251767496215507701345590118336206030396418383221714899182623115268150785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6497598993600506182870773296620660288251045413302855114212162446300734985312 : Int) * 32429251767496215507701345590118336206030396418383221714899182623115268150785 = (6497598993600506182870773296620660288251045413302855114212162446300734985312 : Int) * 32429251767496215507701345590118336206030396418383221714899182623115268150785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082P02LogY ^ 2) * q11EdgeS002G001082P02LogH3)) = q11EdgeS002G001082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P02LogY ^ 2) 2 3 q11EdgeS002G001082P02LogH3 q11EdgeS002G001082P02LogH2 q11EdgeS002G001082P02LogH3_exact hBridge32
theorem q11EdgeS002G001082P02LogH1_exact : hsum (q11EdgeS002G001082P02LogY ^ 2) 1 5 = q11EdgeS002G001082P02LogH1 := by
  have hBridge1 : q11EdgeS002G001082P02LogY = N3.frac (-105331707711) (2093691547841) := rfl
  have hInt2 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105331707711 : Int) * (-105331707711 : Int) * (4383544297500842391761281 : Int) = (11094768649315536859521 : Int) * 2093691547841 * 2093691547841 := rfl
  have hBridge6 : (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogY) = N3.frac (11094768649315536859521) (4383544297500842391761281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P02LogY ^ 2) = (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogY) := pow_two q11EdgeS002G001082P02LogY
  have hBridge8 : (q11EdgeS002G001082P02LogY ^ 2) = N3.frac (11094768649315536859521) (4383544297500842391761281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P02LogH1 = N3.frac (142371329730457218714956085404790496307889601078141170668796914697142400195405505478312124707659822241) (426465184972881448428386240741787118524791168337042020924870361753824575305738570716694367140098266755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P02LogH2 = N3.frac (6497598993600506182870773296620660288251045413302855114212162446300734985312) (32429251767496215507701345590118336206030396418383221714899182623115268150785) := rfl
  have hInt19 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32429251767496215507701345590118336206030396418383221714899182623115268150785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (142155061657627149476128746913929039508263722779014006974956787251274858435246190238898122380032755585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11094768649315536859521 : Int) * (6497598993600506182870773296620660288251045413302855114212162446300734985312 : Int) * (142155061657627149476128746913929039508263722779014006974956787251274858435246190238898122380032755585 : Int) = (72089357610023079609112830287152266541959433042387897946709148622513920053105079804667442542355552 : Int) * 4383544297500842391761281 * 32429251767496215507701345590118336206030396418383221714899182623115268150785 := rfl
  have hBridge23 : ((q11EdgeS002G001082P02LogY ^ 2) * q11EdgeS002G001082P02LogH2) = N3.frac (72089357610023079609112830287152266541959433042387897946709148622513920053105079804667442542355552) (142155061657627149476128746913929039508263722779014006974956787251274858435246190238898122380032755585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (142155061657627149476128746913929039508263722779014006974956787251274858435246190238898122380032755585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (426465184972881448428386240741787118524791168337042020924870361753824575305738570716694367140098266755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 142155061657627149476128746913929039508263722779014006974956787251274858435246190238898122380032755585 + (72089357610023079609112830287152266541959433042387897946709148622513920053105079804667442542355552 : Int) * 3) * (426465184972881448428386240741787118524791168337042020924870361753824575305738570716694367140098266755 : Int) = (142371329730457218714956085404790496307889601078141170668796914697142400195405505478312124707659822241 : Int) * 3 * 142155061657627149476128746913929039508263722779014006974956787251274858435246190238898122380032755585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082P02LogY ^ 2) * q11EdgeS002G001082P02LogH2)) = N3.frac (142371329730457218714956085404790496307889601078141170668796914697142400195405505478312124707659822241) (426465184972881448428386240741787118524791168337042020924870361753824575305738570716694367140098266755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (426465184972881448428386240741787118524791168337042020924870361753824575305738570716694367140098266755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (426465184972881448428386240741787118524791168337042020924870361753824575305738570716694367140098266755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (142371329730457218714956085404790496307889601078141170668796914697142400195405505478312124707659822241 : Int) * 426465184972881448428386240741787118524791168337042020924870361753824575305738570716694367140098266755 = (142371329730457218714956085404790496307889601078141170668796914697142400195405505478312124707659822241 : Int) * 426465184972881448428386240741787118524791168337042020924870361753824575305738570716694367140098266755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082P02LogY ^ 2) * q11EdgeS002G001082P02LogH2)) = q11EdgeS002G001082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P02LogY ^ 2) 1 4 q11EdgeS002G001082P02LogH2 q11EdgeS002G001082P02LogH1 q11EdgeS002G001082P02LogH2_exact hBridge32
theorem q11EdgeS002G001082P02LogH0_exact : hsum (q11EdgeS002G001082P02LogY ^ 2) 0 6 = q11EdgeS002G001082P02LogH0 := by
  have hBridge1 : q11EdgeS002G001082P02LogY = N3.frac (-105331707711) (2093691547841) := rfl
  have hInt2 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105331707711 : Int) * (-105331707711 : Int) * (4383544297500842391761281 : Int) = (11094768649315536859521 : Int) * 2093691547841 * 2093691547841 := rfl
  have hBridge6 : (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogY) = N3.frac (11094768649315536859521) (4383544297500842391761281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P02LogY ^ 2) = (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogY) := pow_two q11EdgeS002G001082P02LogY
  have hBridge8 : (q11EdgeS002G001082P02LogY ^ 2) = N3.frac (11094768649315536859521) (4383544297500842391761281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P02LogH0 = N3.frac (623669535545390419310996861294221296522117312709187193755867000437674444862237165837636383200525525072227276751747758022306572) (623143009890172138720029058596228764007679986290970921859283101593526808365814676865031928020333904187306466214103719939504385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P02LogH1 = N3.frac (142371329730457218714956085404790496307889601078141170668796914697142400195405505478312124707659822241) (426465184972881448428386240741787118524791168337042020924870361753824575305738570716694367140098266755) := rfl
  have hInt19 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (426465184972881448428386240741787118524791168337042020924870361753824575305738570716694367140098266755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (623143009890172138720029058596228764007679986290970921859283101593526808365814676865031928020333904187306466214103719939504385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11094768649315536859521 : Int) * (142371329730457218714956085404790496307889601078141170668796914697142400195405505478312124707659822241 : Int) * (623143009890172138720029058596228764007679986290970921859283101593526808365814676865031928020333904187306466214103719939504385 : Int) = (526525655218280590967802697992532514437326418216271896583898844147636496422488972604455180191620884920810537644038082802187 : Int) * 4383544297500842391761281 * 426465184972881448428386240741787118524791168337042020924870361753824575305738570716694367140098266755 := rfl
  have hBridge23 : ((q11EdgeS002G001082P02LogY ^ 2) * q11EdgeS002G001082P02LogH1) = N3.frac (526525655218280590967802697992532514437326418216271896583898844147636496422488972604455180191620884920810537644038082802187) (623143009890172138720029058596228764007679986290970921859283101593526808365814676865031928020333904187306466214103719939504385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (623143009890172138720029058596228764007679986290970921859283101593526808365814676865031928020333904187306466214103719939504385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (623143009890172138720029058596228764007679986290970921859283101593526808365814676865031928020333904187306466214103719939504385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 623143009890172138720029058596228764007679986290970921859283101593526808365814676865031928020333904187306466214103719939504385 + (526525655218280590967802697992532514437326418216271896583898844147636496422488972604455180191620884920810537644038082802187 : Int) * 1) * (623143009890172138720029058596228764007679986290970921859283101593526808365814676865031928020333904187306466214103719939504385 : Int) = (623669535545390419310996861294221296522117312709187193755867000437674444862237165837636383200525525072227276751747758022306572 : Int) * 1 * 623143009890172138720029058596228764007679986290970921859283101593526808365814676865031928020333904187306466214103719939504385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082P02LogY ^ 2) * q11EdgeS002G001082P02LogH1)) = N3.frac (623669535545390419310996861294221296522117312709187193755867000437674444862237165837636383200525525072227276751747758022306572) (623143009890172138720029058596228764007679986290970921859283101593526808365814676865031928020333904187306466214103719939504385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (623143009890172138720029058596228764007679986290970921859283101593526808365814676865031928020333904187306466214103719939504385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (623143009890172138720029058596228764007679986290970921859283101593526808365814676865031928020333904187306466214103719939504385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (623669535545390419310996861294221296522117312709187193755867000437674444862237165837636383200525525072227276751747758022306572 : Int) * 623143009890172138720029058596228764007679986290970921859283101593526808365814676865031928020333904187306466214103719939504385 = (623669535545390419310996861294221296522117312709187193755867000437674444862237165837636383200525525072227276751747758022306572 : Int) * 623143009890172138720029058596228764007679986290970921859283101593526808365814676865031928020333904187306466214103719939504385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082P02LogY ^ 2) * q11EdgeS002G001082P02LogH1)) = q11EdgeS002G001082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P02LogY ^ 2) 0 5 q11EdgeS002G001082P02LogH1 q11EdgeS002G001082P02LogH0 q11EdgeS002G001082P02LogH1_exact hBridge32
theorem q11EdgeS002G001082P02LogP0_exact : (q11EdgeS002G001082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G001082P02LogP0 := by
  have hBridge1 : q11EdgeS002G001082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G001082P02LogP1_exact : (q11EdgeS002G001082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G001082P02LogP1 := by
  have hBridge1 : q11EdgeS002G001082P02LogP1 = N3.frac (11094768649315536859521) (4383544297500842391761281) := rfl
  have hBridge2 : q11EdgeS002G001082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082P02LogY = N3.frac (-105331707711) (2093691547841) := rfl
  have hInt4 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105331707711 : Int) * (-105331707711 : Int) * (4383544297500842391761281 : Int) = (11094768649315536859521 : Int) * 2093691547841 * 2093691547841 := rfl
  have hBridge8 : (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogY) = N3.frac (11094768649315536859521) (4383544297500842391761281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P02LogY ^ 2) = (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogY) := pow_two q11EdgeS002G001082P02LogY
  have hBridge10 : (q11EdgeS002G001082P02LogY ^ 2) = N3.frac (11094768649315536859521) (4383544297500842391761281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11094768649315536859521 : Int) * (4383544297500842391761281 : Int) = (11094768649315536859521 : Int) * 1 * 4383544297500842391761281 := rfl
  have hBridge15 : (q11EdgeS002G001082P02LogP0 * (q11EdgeS002G001082P02LogY ^ 2)) = N3.frac (11094768649315536859521) (4383544297500842391761281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11094768649315536859521 : Int) * 4383544297500842391761281 = (11094768649315536859521 : Int) * 4383544297500842391761281 := rfl
  have hBridge19 : (q11EdgeS002G001082P02LogP0 * (q11EdgeS002G001082P02LogY ^ 2)) = q11EdgeS002G001082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P02LogY ^ 2) 0 q11EdgeS002G001082P02LogP0 q11EdgeS002G001082P02LogP1 q11EdgeS002G001082P02LogP0_exact hBridge19
theorem q11EdgeS002G001082P02LogP2_exact : (q11EdgeS002G001082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G001082P02LogP2 := by
  have hBridge1 : q11EdgeS002G001082P02LogP2 = N3.frac (123093891381834902114334579423974375288349441) (19215460608152153829452849327314074474105290760961) := rfl
  have hBridge2 : q11EdgeS002G001082P02LogP1 = N3.frac (11094768649315536859521) (4383544297500842391761281) := rfl
  have hBridge3 : q11EdgeS002G001082P02LogY = N3.frac (-105331707711) (2093691547841) := rfl
  have hInt4 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105331707711 : Int) * (-105331707711 : Int) * (4383544297500842391761281 : Int) = (11094768649315536859521 : Int) * 2093691547841 * 2093691547841 := rfl
  have hBridge8 : (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogY) = N3.frac (11094768649315536859521) (4383544297500842391761281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P02LogY ^ 2) = (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogY) := pow_two q11EdgeS002G001082P02LogY
  have hBridge10 : (q11EdgeS002G001082P02LogY ^ 2) = N3.frac (11094768649315536859521) (4383544297500842391761281) := hBridge9.trans hBridge8
  have hInt11 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19215460608152153829452849327314074474105290760961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11094768649315536859521 : Int) * (11094768649315536859521 : Int) * (19215460608152153829452849327314074474105290760961 : Int) = (123093891381834902114334579423974375288349441 : Int) * 4383544297500842391761281 * 4383544297500842391761281 := rfl
  have hBridge15 : (q11EdgeS002G001082P02LogP1 * (q11EdgeS002G001082P02LogY ^ 2)) = N3.frac (123093891381834902114334579423974375288349441) (19215460608152153829452849327314074474105290760961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19215460608152153829452849327314074474105290760961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19215460608152153829452849327314074474105290760961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (123093891381834902114334579423974375288349441 : Int) * 19215460608152153829452849327314074474105290760961 = (123093891381834902114334579423974375288349441 : Int) * 19215460608152153829452849327314074474105290760961 := rfl
  have hBridge19 : (q11EdgeS002G001082P02LogP1 * (q11EdgeS002G001082P02LogY ^ 2)) = q11EdgeS002G001082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P02LogY ^ 2) 1 q11EdgeS002G001082P02LogP1 q11EdgeS002G001082P02LogP2 q11EdgeS002G001082P02LogP1_exact hBridge19
theorem q11EdgeS002G001082P02LogP3_exact : (q11EdgeS002G001082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G001082P02LogP3 := by
  have hBridge1 : q11EdgeS002G001082P02LogP3 = N3.frac (1365698247025433819984946377369376953996634932518338860432775877761) (84231822772717442877146352182125548587091938749047329129608266553546151041) := rfl
  have hBridge2 : q11EdgeS002G001082P02LogP2 = N3.frac (123093891381834902114334579423974375288349441) (19215460608152153829452849327314074474105290760961) := rfl
  have hBridge3 : q11EdgeS002G001082P02LogY = N3.frac (-105331707711) (2093691547841) := rfl
  have hInt4 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105331707711 : Int) * (-105331707711 : Int) * (4383544297500842391761281 : Int) = (11094768649315536859521 : Int) * 2093691547841 * 2093691547841 := rfl
  have hBridge8 : (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogY) = N3.frac (11094768649315536859521) (4383544297500842391761281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P02LogY ^ 2) = (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogY) := pow_two q11EdgeS002G001082P02LogY
  have hBridge10 : (q11EdgeS002G001082P02LogY ^ 2) = N3.frac (11094768649315536859521) (4383544297500842391761281) := hBridge9.trans hBridge8
  have hInt11 : (19215460608152153829452849327314074474105290760961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (84231822772717442877146352182125548587091938749047329129608266553546151041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (123093891381834902114334579423974375288349441 : Int) * (11094768649315536859521 : Int) * (84231822772717442877146352182125548587091938749047329129608266553546151041 : Int) = (1365698247025433819984946377369376953996634932518338860432775877761 : Int) * 19215460608152153829452849327314074474105290760961 * 4383544297500842391761281 := rfl
  have hBridge15 : (q11EdgeS002G001082P02LogP2 * (q11EdgeS002G001082P02LogY ^ 2)) = N3.frac (1365698247025433819984946377369376953996634932518338860432775877761) (84231822772717442877146352182125548587091938749047329129608266553546151041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (84231822772717442877146352182125548587091938749047329129608266553546151041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (84231822772717442877146352182125548587091938749047329129608266553546151041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1365698247025433819984946377369376953996634932518338860432775877761 : Int) * 84231822772717442877146352182125548587091938749047329129608266553546151041 = (1365698247025433819984946377369376953996634932518338860432775877761 : Int) * 84231822772717442877146352182125548587091938749047329129608266553546151041 := rfl
  have hBridge19 : (q11EdgeS002G001082P02LogP2 * (q11EdgeS002G001082P02LogY ^ 2)) = q11EdgeS002G001082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P02LogY ^ 2) 2 q11EdgeS002G001082P02LogP2 q11EdgeS002G001082P02LogP3 q11EdgeS002G001082P02LogP2_exact hBridge19
theorem q11EdgeS002G001082P02LogP4_exact : (q11EdgeS002G001082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G001082P02LogP4 := by
  have hBridge1 : q11EdgeS002G001082P02LogP4 = N3.frac (15152106095522968787513032986954558949275699450263227682496708784386851142294150125012481) (369233926383447141496438303672542959761723955270166251883004642211103528403236857763371746441643521) := rfl
  have hBridge2 : q11EdgeS002G001082P02LogP3 = N3.frac (1365698247025433819984946377369376953996634932518338860432775877761) (84231822772717442877146352182125548587091938749047329129608266553546151041) := rfl
  have hBridge3 : q11EdgeS002G001082P02LogY = N3.frac (-105331707711) (2093691547841) := rfl
  have hInt4 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105331707711 : Int) * (-105331707711 : Int) * (4383544297500842391761281 : Int) = (11094768649315536859521 : Int) * 2093691547841 * 2093691547841 := rfl
  have hBridge8 : (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogY) = N3.frac (11094768649315536859521) (4383544297500842391761281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P02LogY ^ 2) = (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogY) := pow_two q11EdgeS002G001082P02LogY
  have hBridge10 : (q11EdgeS002G001082P02LogY ^ 2) = N3.frac (11094768649315536859521) (4383544297500842391761281) := hBridge9.trans hBridge8
  have hInt11 : (84231822772717442877146352182125548587091938749047329129608266553546151041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (369233926383447141496438303672542959761723955270166251883004642211103528403236857763371746441643521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1365698247025433819984946377369376953996634932518338860432775877761 : Int) * (11094768649315536859521 : Int) * (369233926383447141496438303672542959761723955270166251883004642211103528403236857763371746441643521 : Int) = (15152106095522968787513032986954558949275699450263227682496708784386851142294150125012481 : Int) * 84231822772717442877146352182125548587091938749047329129608266553546151041 * 4383544297500842391761281 := rfl
  have hBridge15 : (q11EdgeS002G001082P02LogP3 * (q11EdgeS002G001082P02LogY ^ 2)) = N3.frac (15152106095522968787513032986954558949275699450263227682496708784386851142294150125012481) (369233926383447141496438303672542959761723955270166251883004642211103528403236857763371746441643521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (369233926383447141496438303672542959761723955270166251883004642211103528403236857763371746441643521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (369233926383447141496438303672542959761723955270166251883004642211103528403236857763371746441643521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15152106095522968787513032986954558949275699450263227682496708784386851142294150125012481 : Int) * 369233926383447141496438303672542959761723955270166251883004642211103528403236857763371746441643521 = (15152106095522968787513032986954558949275699450263227682496708784386851142294150125012481 : Int) * 369233926383447141496438303672542959761723955270166251883004642211103528403236857763371746441643521 := rfl
  have hBridge19 : (q11EdgeS002G001082P02LogP3 * (q11EdgeS002G001082P02LogY ^ 2)) = q11EdgeS002G001082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P02LogY ^ 2) 3 q11EdgeS002G001082P02LogP3 q11EdgeS002G001082P02LogP4 q11EdgeS002G001082P02LogP3_exact hBridge19
theorem q11EdgeS002G001082P02LogP5_exact : (q11EdgeS002G001082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G001082P02LogP5 := by
  have hBridge1 : q11EdgeS002G001082P02LogP5 = N3.frac (168109111679711081335615459871900634206607731211115113031450135666422139131598895270093512562164316805668681601) (1618553272442005555116958593756438348071896068288236160673462601541628073677440719129953059793075075811185626530139532310401) := rfl
  have hBridge2 : q11EdgeS002G001082P02LogP4 = N3.frac (15152106095522968787513032986954558949275699450263227682496708784386851142294150125012481) (369233926383447141496438303672542959761723955270166251883004642211103528403236857763371746441643521) := rfl
  have hBridge3 : q11EdgeS002G001082P02LogY = N3.frac (-105331707711) (2093691547841) := rfl
  have hInt4 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105331707711 : Int) * (-105331707711 : Int) * (4383544297500842391761281 : Int) = (11094768649315536859521 : Int) * 2093691547841 * 2093691547841 := rfl
  have hBridge8 : (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogY) = N3.frac (11094768649315536859521) (4383544297500842391761281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P02LogY ^ 2) = (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogY) := pow_two q11EdgeS002G001082P02LogY
  have hBridge10 : (q11EdgeS002G001082P02LogY ^ 2) = N3.frac (11094768649315536859521) (4383544297500842391761281) := hBridge9.trans hBridge8
  have hInt11 : (369233926383447141496438303672542959761723955270166251883004642211103528403236857763371746441643521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1618553272442005555116958593756438348071896068288236160673462601541628073677440719129953059793075075811185626530139532310401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15152106095522968787513032986954558949275699450263227682496708784386851142294150125012481 : Int) * (11094768649315536859521 : Int) * (1618553272442005555116958593756438348071896068288236160673462601541628073677440719129953059793075075811185626530139532310401 : Int) = (168109111679711081335615459871900634206607731211115113031450135666422139131598895270093512562164316805668681601 : Int) * 369233926383447141496438303672542959761723955270166251883004642211103528403236857763371746441643521 * 4383544297500842391761281 := rfl
  have hBridge15 : (q11EdgeS002G001082P02LogP4 * (q11EdgeS002G001082P02LogY ^ 2)) = N3.frac (168109111679711081335615459871900634206607731211115113031450135666422139131598895270093512562164316805668681601) (1618553272442005555116958593756438348071896068288236160673462601541628073677440719129953059793075075811185626530139532310401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1618553272442005555116958593756438348071896068288236160673462601541628073677440719129953059793075075811185626530139532310401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1618553272442005555116958593756438348071896068288236160673462601541628073677440719129953059793075075811185626530139532310401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (168109111679711081335615459871900634206607731211115113031450135666422139131598895270093512562164316805668681601 : Int) * 1618553272442005555116958593756438348071896068288236160673462601541628073677440719129953059793075075811185626530139532310401 = (168109111679711081335615459871900634206607731211115113031450135666422139131598895270093512562164316805668681601 : Int) * 1618553272442005555116958593756438348071896068288236160673462601541628073677440719129953059793075075811185626530139532310401 := rfl
  have hBridge19 : (q11EdgeS002G001082P02LogP4 * (q11EdgeS002G001082P02LogY ^ 2)) = q11EdgeS002G001082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P02LogY ^ 2) 4 q11EdgeS002G001082P02LogP4 q11EdgeS002G001082P02LogP5 q11EdgeS002G001082P02LogP4_exact hBridge19
theorem q11EdgeS002G001082P02LogP6_exact : (q11EdgeS002G001082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G001082P02LogP6 := by
  have hBridge1 : q11EdgeS002G001082P02LogP6 = N3.frac (1865131701928342855736556547123743812854364167953019947364538472812981789149471742717519528021946613707897804919567145291804014373121) (7094999967614480806538165336504157385472626565227533983112833252877481042702684655115230271220675126949464883508677505998308859209551144305585383681) := rfl
  have hBridge2 : q11EdgeS002G001082P02LogP5 = N3.frac (168109111679711081335615459871900634206607731211115113031450135666422139131598895270093512562164316805668681601) (1618553272442005555116958593756438348071896068288236160673462601541628073677440719129953059793075075811185626530139532310401) := rfl
  have hBridge3 : q11EdgeS002G001082P02LogY = N3.frac (-105331707711) (2093691547841) := rfl
  have hInt4 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105331707711 : Int) * (-105331707711 : Int) * (4383544297500842391761281 : Int) = (11094768649315536859521 : Int) * 2093691547841 * 2093691547841 := rfl
  have hBridge8 : (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogY) = N3.frac (11094768649315536859521) (4383544297500842391761281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P02LogY ^ 2) = (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogY) := pow_two q11EdgeS002G001082P02LogY
  have hBridge10 : (q11EdgeS002G001082P02LogY ^ 2) = N3.frac (11094768649315536859521) (4383544297500842391761281) := hBridge9.trans hBridge8
  have hInt11 : (1618553272442005555116958593756438348071896068288236160673462601541628073677440719129953059793075075811185626530139532310401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7094999967614480806538165336504157385472626565227533983112833252877481042702684655115230271220675126949464883508677505998308859209551144305585383681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (168109111679711081335615459871900634206607731211115113031450135666422139131598895270093512562164316805668681601 : Int) * (11094768649315536859521 : Int) * (7094999967614480806538165336504157385472626565227533983112833252877481042702684655115230271220675126949464883508677505998308859209551144305585383681 : Int) = (1865131701928342855736556547123743812854364167953019947364538472812981789149471742717519528021946613707897804919567145291804014373121 : Int) * 1618553272442005555116958593756438348071896068288236160673462601541628073677440719129953059793075075811185626530139532310401 * 4383544297500842391761281 := rfl
  have hBridge15 : (q11EdgeS002G001082P02LogP5 * (q11EdgeS002G001082P02LogY ^ 2)) = N3.frac (1865131701928342855736556547123743812854364167953019947364538472812981789149471742717519528021946613707897804919567145291804014373121) (7094999967614480806538165336504157385472626565227533983112833252877481042702684655115230271220675126949464883508677505998308859209551144305585383681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7094999967614480806538165336504157385472626565227533983112833252877481042702684655115230271220675126949464883508677505998308859209551144305585383681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7094999967614480806538165336504157385472626565227533983112833252877481042702684655115230271220675126949464883508677505998308859209551144305585383681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1865131701928342855736556547123743812854364167953019947364538472812981789149471742717519528021946613707897804919567145291804014373121 : Int) * 7094999967614480806538165336504157385472626565227533983112833252877481042702684655115230271220675126949464883508677505998308859209551144305585383681 = (1865131701928342855736556547123743812854364167953019947364538472812981789149471742717519528021946613707897804919567145291804014373121 : Int) * 7094999967614480806538165336504157385472626565227533983112833252877481042702684655115230271220675126949464883508677505998308859209551144305585383681 := rfl
  have hBridge19 : (q11EdgeS002G001082P02LogP5 * (q11EdgeS002G001082P02LogY ^ 2)) = q11EdgeS002G001082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P02LogY ^ 2) 5 q11EdgeS002G001082P02LogP5 q11EdgeS002G001082P02LogP6 q11EdgeS002G001082P02LogP5_exact hBridge19
def q11EdgeS002G001082P02LogPositive : QI := ⟨((1413522442231 : Rat) / 1099511627776), ((706761221117 : Rat) / 549755813888)⟩
theorem q11EdgeS002G001082P02LogPositive_exact : logPos q11EdgeS002G001082P02LogArgument q11EdgeS002G001082P02LogK = q11EdgeS002G001082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G001082P02LogArgument q11EdgeS002G001082P02LogK q11EdgeS002G001082P02LogDown q11EdgeS002G001082P02LogUp q11EdgeS002G001082P02LogY q11EdgeS002G001082P02LogH0 q11EdgeS002G001082P02LogP6 q11EdgeS002G001082P02LogPositive
    q11EdgeS002G001082P02LogDown_exact q11EdgeS002G001082P02LogUp_exact q11EdgeS002G001082P02LogY_exact q11EdgeS002G001082P02LogH0_exact q11EdgeS002G001082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P02LogDown = N3.frac (994179920065) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G001082P02LogUp = N3.frac (497089960033) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G001082P02LogY = N3.frac (-105331707711) (2093691547841) := rfl
  have hBridge7 : q11EdgeS002G001082P02LogH0 = N3.frac (623669535545390419310996861294221296522117312709187193755867000437674444862237165837636383200525525072227276751747758022306572) (623143009890172138720029058596228764007679986290970921859283101593526808365814676865031928020333904187306466214103719939504385) := rfl
  have hBridge8 : q11EdgeS002G001082P02LogP6 = N3.frac (1865131701928342855736556547123743812854364167953019947364538472812981789149471742717519528021946613707897804919567145291804014373121) (7094999967614480806538165336504157385472626565227533983112833252877481042702684655115230271220675126949464883508677505998308859209551144305585383681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (994179920065 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 994179920064 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G001082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2093691547841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2093691547840 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-105331707711 : Int) * 1 < (0 : Int) * 2093691547841 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105331707710 rfl
  have hBridge16 : q11EdgeS002G001082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G001082P02LogY) = N3.frac (105331707711) (2093691547841) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-105331707711) (2093691547841))
  have hInt18 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (623143009890172138720029058596228764007679986290970921859283101593526808365814676865031928020333904187306466214103719939504385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1304669252903254076530671008240836287560565820908940569990285098569966397033551118556503950824777390779572266432434788704656910713056782785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-105331707711 : Int) * (623669535545390419310996861294221296522117312709187193755867000437674444862237165837636383200525525072227276751747758022306572 : Int) * (1304669252903254076530671008240836287560565820908940569990285098569966397033551118556503950824777390779572266432434788704656910713056782785 : Int) = (-65692177226322188620245651401881326778619121629136891037077307181491433698803350813570949998376945308502645678576600356405151259938376692 : Int) * 2093691547841 * 623143009890172138720029058596228764007679986290970921859283101593526808365814676865031928020333904187306466214103719939504385 := rfl
  have hBridge22 : (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogH0) = N3.frac (-65692177226322188620245651401881326778619121629136891037077307181491433698803350813570949998376945308502645678576600356405151259938376692) (1304669252903254076530671008240836287560565820908940569990285098569966397033551118556503950824777390779572266432434788704656910713056782785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1304669252903254076530671008240836287560565820908940569990285098569966397033551118556503950824777390779572266432434788704656910713056782785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1304669252903254076530671008240836287560565820908940569990285098569966397033551118556503950824777390779572266432434788704656910713056782785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-65692177226322188620245651401881326778619121629136891037077307181491433698803350813570949998376945308502645678576600356405151259938376692 : Int) * (1304669252903254076530671008240836287560565820908940569990285098569966397033551118556503950824777390779572266432434788704656910713056782785 : Int) = (-131384354452644377240491302803762653557238243258273782074154614362982867397606701627141899996753890617005291357153200712810302519876753384 : Int) * 1 * 1304669252903254076530671008240836287560565820908940569990285098569966397033551118556503950824777390779572266432434788704656910713056782785 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogH0)) = N3.frac (-131384354452644377240491302803762653557238243258273782074154614362982867397606701627141899996753890617005291357153200712810302519876753384) (1304669252903254076530671008240836287560565820908940569990285098569966397033551118556503950824777390779572266432434788704656910713056782785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7094999967614480806538165336504157385472626565227533983112833252877481042702684655115230271220675126949464883508677505998308859209551144305585383681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14854741464126607192206477456225761896321655200687010973454935808567988251429318453534325724765153543023834304539957762488498837366828083092013815060658752182721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (105331707711 : Int) * (1865131701928342855736556547123743812854364167953019947364538472812981789149471742717519528021946613707897804919567145291804014373121 : Int) * (14854741464126607192206477456225761896321655200687010973454935808567988251429318453534325724765153543023834304539957762488498837366828083092013815060658752182721 : Int) = (196457507270036184747038013839261581043620571149579210275554171184751317781057988893975559764542354708326517520046344412514970245846024066836031 : Int) * 2093691547841 * 7094999967614480806538165336504157385472626565227533983112833252877481042702684655115230271220675126949464883508677505998308859209551144305585383681 := rfl
  have hBridge32 : ((-q11EdgeS002G001082P02LogY) * q11EdgeS002G001082P02LogP6) = N3.frac (196457507270036184747038013839261581043620571149579210275554171184751317781057988893975559764542354708326517520046344412514970245846024066836031) (14854741464126607192206477456225761896321655200687010973454935808567988251429318453534325724765153543023834304539957762488498837366828083092013815060658752182721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2093691547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-105331707711 : Int) * (-105331707711 : Int) * (4383544297500842391761281 : Int) = (11094768649315536859521 : Int) * 2093691547841 * 2093691547841 := rfl
  have hBridge37 : (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogY) = N3.frac (11094768649315536859521) (4383544297500842391761281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G001082P02LogY ^ 2) = (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogY) := pow_two q11EdgeS002G001082P02LogY
  have hBridge39 : (q11EdgeS002G001082P02LogY ^ 2) = N3.frac (11094768649315536859521) (4383544297500842391761281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4383544297500842391761281 - (11094768649315536859521 : Int) * 1) * (4383544297500842391761281 : Int) = (4372449528851526854901760 : Int) * 1 * 4383544297500842391761281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G001082P02LogY ^ 2)) = N3.frac (4372449528851526854901760) (4383544297500842391761281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14854741464126607192206477456225761896321655200687010973454935808567988251429318453534325724765153543023834304539957762488498837366828083092013815060658752182721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4383544297500842391761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14817144052373783953772325151051440649553489822631101830761575227343697601631205360868585339572750649800308332262334480968064744969316630432808650007476604764160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4372449528851526854901760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (196457507270036184747038013839261581043620571149579210275554171184751317781057988893975559764542354708326517520046344412514970245846024066836031 : Int) * 4383544297500842391761281 * (14817144052373783953772325151051440649553489822631101830761575227343697601631205360868585339572750649800308332262334480968064744969316630432808650007476604764160 : Int) = (196457507270036184747038013839261581043620571149579210275554171184751317781057988893975559764542354708326517520046344412514970245846024066836031 : Int) * 14854741464126607192206477456225761896321655200687010973454935808567988251429318453534325724765153543023834304539957762488498837366828083092013815060658752182721 * (4372449528851526854901760 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G001082P02LogY) * q11EdgeS002G001082P02LogP6) / ((1 : Rat) - (q11EdgeS002G001082P02LogY ^ 2))) = N3.frac (196457507270036184747038013839261581043620571149579210275554171184751317781057988893975559764542354708326517520046344412514970245846024066836031) (14817144052373783953772325151051440649553489822631101830761575227343697601631205360868585339572750649800308332262334480968064744969316630432808650007476604764160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14817144052373783953772325151051440649553489822631101830761575227343697601631205360868585339572750649800308332262334480968064744969316630432808650007476604764160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7408572026186891976886162575525720324776744911315550915380787613671848800815602680434292669786375324900154166131167240484032372484658315216404325003738302382080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (196457507270036184747038013839261581043620571149579210275554171184751317781057988893975559764542354708326517520046344412514970245846024066836031 : Int) * (7408572026186891976886162575525720324776744911315550915380787613671848800815602680434292669786375324900154166131167240484032372484658315216404325003738302382080 : Int) = (196457507270036184747038013839261581043620571149579210275554171184751317781057988893975559764542354708326517520046344412514970245846024066836031 : Int) * 1 * 14817144052373783953772325151051440649553489822631101830761575227343697601631205360868585339572750649800308332262334480968064744969316630432808650007476604764160 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G001082P02LogY) * q11EdgeS002G001082P02LogP6) / ((1 : Rat) - (q11EdgeS002G001082P02LogY ^ 2)))) = N3.frac (196457507270036184747038013839261581043620571149579210275554171184751317781057988893975559764542354708326517520046344412514970245846024066836031) (7408572026186891976886162575525720324776744911315550915380787613671848800815602680434292669786375324900154166131167240484032372484658315216404325003738302382080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G001082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G001082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G001082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G001082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((497089960033 : Int) * 1099511627776 - (994179920065 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G001082P02LogUp - q11EdgeS002G001082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (994179920065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (994179920065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (994179920065 : Int) = (1 : Int) * 1099511627776 * (994179920065 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G001082P02LogUp - q11EdgeS002G001082P02LogDown) / q11EdgeS002G001082P02LogDown) = N3.frac (1) (994179920065) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1304669252903254076530671008240836287560565820908940569990285098569966397033551118556503950824777390779572266432434788704656910713056782785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7408572026186891976886162575525720324776744911315550915380787613671848800815602680434292669786375324900154166131167240484032372484658315216404325003738302382080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (570460046016390682220234518315480465007809358171297420484320646252732357662801406393440535573550900017311870792099877517270492681318690271663133025287849283420160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-131384354452644377240491302803762653557238243258273782074154614362982867397606701627141899996753890617005291357153200712810302519876753384 : Int) * 7408572026186891976886162575525720324776744911315550915380787613671848800815602680434292669786375324900154166131167240484032372484658315216404325003738302382080 - (196457507270036184747038013839261581043620571149579210275554171184751317781057988893975559764542354708326517520046344412514970245846024066836031 : Int) * 1304669252903254076530671008240836287560565820908940569990285098569966397033551118556503950824777390779572266432434788704656910713056782785) * (570460046016390682220234518315480465007809358171297420484320646252732357662801406393440535573550900017311870792099877517270492681318690271663133025287849283420160 : Int) = (-57447145872492706301967905136388070050087936291221378479473173110730581060274750329669475631482384129677936409613154034533590817549390326689303473057396653129971 : Int) * 1304669252903254076530671008240836287560565820908940569990285098569966397033551118556503950824777390779572266432434788704656910713056782785 * 7408572026186891976886162575525720324776744911315550915380787613671848800815602680434292669786375324900154166131167240484032372484658315216404325003738302382080 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082P02LogY) * q11EdgeS002G001082P02LogP6) / ((1 : Rat) - (q11EdgeS002G001082P02LogY ^ 2))))) = N3.frac (-57447145872492706301967905136388070050087936291221378479473173110730581060274750329669475631482384129677936409613154034533590817549390326689303473057396653129971) (570460046016390682220234518315480465007809358171297420484320646252732357662801406393440535573550900017311870792099877517270492681318690271663133025287849283420160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G001082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (570460046016390682220234518315480465007809358171297420484320646252732357662801406393440535573550900017311870792099877517270492681318690271663133025287849283420160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (54403309442175930234931423026607557774334846322183363007003845811150775686531201018661550099711503984194933966836917640425729053623074557462991049317154816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-57447145872492706301967905136388070050087936291221378479473173110730581060274750329669475631482384129677936409613154034533590817549390326689303473057396653129971 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 570460046016390682220234518315480465007809358171297420484320646252732357662801406393440535573550900017311870792099877517270492681318690271663133025287849283420160) * (54403309442175930234931423026607557774334846322183363007003845811150775686531201018661550099711503984194933966836917640425729053623074557462991049317154816000000000000000000000 : Int) = (69940414349005033299433075246849925525030790147447762888492548944839589832613455232619816659689544601353618714686268903626277672971309941382810750897606640155631105736534732669 : Int) * 570460046016390682220234518315480465007809358171297420484320646252732357662801406393440535573550900017311870792099877517270492681318690271663133025287849283420160 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082P02LogY) * q11EdgeS002G001082P02LogP6) / ((1 : Rat) - (q11EdgeS002G001082P02LogY ^ 2))))) + ((q11EdgeS002G001082P02LogK : Rat) * L2.lo)) = N3.frac (69940414349005033299433075246849925525030790147447762888492548944839589832613455232619816659689544601353618714686268903626277672971309941382810750897606640155631105736534732669) (54403309442175930234931423026607557774334846322183363007003845811150775686531201018661550099711503984194933966836917640425729053623074557462991049317154816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1304669252903254076530671008240836287560565820908940569990285098569966397033551118556503950824777390779572266432434788704656910713056782785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7408572026186891976886162575525720324776744911315550915380787613671848800815602680434292669786375324900154166131167240484032372484658315216404325003738302382080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (570460046016390682220234518315480465007809358171297420484320646252732357662801406393440535573550900017311870792099877517270492681318690271663133025287849283420160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-131384354452644377240491302803762653557238243258273782074154614362982867397606701627141899996753890617005291357153200712810302519876753384 : Int) * 7408572026186891976886162575525720324776744911315550915380787613671848800815602680434292669786375324900154166131167240484032372484658315216404325003738302382080 + (196457507270036184747038013839261581043620571149579210275554171184751317781057988893975559764542354708326517520046344412514970245846024066836031 : Int) * 1304669252903254076530671008240836287560565820908940569990285098569966397033551118556503950824777390779572266432434788704656910713056782785) * (570460046016390682220234518315480465007809358171297420484320646252732357662801406393440535573550900017311870792099877517270492681318690271663133025287849283420160 : Int) = (-57447145872492676047511785550815619006233805044937897761905216075532198624932387877966537348552094457441732670090528952249892730412350799383885612769690360381197 : Int) * 1304669252903254076530671008240836287560565820908940569990285098569966397033551118556503950824777390779572266432434788704656910713056782785 * 7408572026186891976886162575525720324776744911315550915380787613671848800815602680434292669786375324900154166131167240484032372484658315216404325003738302382080 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082P02LogY) * q11EdgeS002G001082P02LogP6) / ((1 : Rat) - (q11EdgeS002G001082P02LogY ^ 2))))) = N3.frac (-57447145872492676047511785550815619006233805044937897761905216075532198624932387877966537348552094457441732670090528952249892730412350799383885612769690360381197) (570460046016390682220234518315480465007809358171297420484320646252732357662801406393440535573550900017311870792099877517270492681318690271663133025287849283420160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (570460046016390682220234518315480465007809358171297420484320646252732357662801406393440535573550900017311870792099877517270492681318690271663133025287849283420160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (994179920065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (570460046016390682220234518315480465007809358171297420484320646252732357662801406393440535573550900017311870792099877517270492681318690271663133025287849283420160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-57447145872492676047511785550815619006233805044937897761905216075532198624932387877966537348552094457441732670090528952249892730412350799383885612769690360381197 : Int) * 994179920065 + (1 : Int) * 570460046016390682220234518315480465007809358171297420484320646252732357662801406393440535573550900017311870792099877517270492681318690271663133025287849283420160) * (570460046016390682220234518315480465007809358171297420484320646252732357662801406393440535573550900017311870792099877517270492681318690271663133025287849283420160 : Int) = (-57447145871918876441924203669402200702609639838229399143531144498739533174838395732755344673332187570080482251414973129740231954871699624019997390331029158526733 : Int) * 570460046016390682220234518315480465007809358171297420484320646252732357662801406393440535573550900017311870792099877517270492681318690271663133025287849283420160 * 994179920065 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082P02LogY) * q11EdgeS002G001082P02LogP6) / ((1 : Rat) - (q11EdgeS002G001082P02LogY ^ 2))))) + ((q11EdgeS002G001082P02LogUp - q11EdgeS002G001082P02LogDown) / q11EdgeS002G001082P02LogDown)) = N3.frac (-57447145871918876441924203669402200702609639838229399143531144498739533174838395732755344673332187570080482251414973129740231954871699624019997390331029158526733) (570460046016390682220234518315480465007809358171297420484320646252732357662801406393440535573550900017311870792099877517270492681318690271663133025287849283420160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G001082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (570460046016390682220234518315480465007809358171297420484320646252732357662801406393440535573550900017311870792099877517270492681318690271663133025287849283420160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (54403309442175930234931423026607557774334846322183363007003845811150775686531201018661550099711503984194933966836917640425729053623074557462991049317154816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-57447145871918876441924203669402200702609639838229399143531144498739533174838395732755344673332187570080482251414973129740231954871699624019997390331029158526733 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 570460046016390682220234518315480465007809358171297420484320646252732357662801406393440535573550900017311870792099877517270492681318690271663133025287849283420160) * (54403309442175930234931423026607557774334846322183363007003845811150775686531201018661550099711503984194933966836917640425729053623074557462991049317154816000000000000000000000 : Int) = (69940414349059757979492948976462147310759127005207519002113082633225900670016275427762524071787074906489759083085439083453775403632882441392714379064664142439353436406946386051 : Int) * 570460046016390682220234518315480465007809358171297420484320646252732357662801406393440535573550900017311870792099877517270492681318690271663133025287849283420160 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082P02LogY) * q11EdgeS002G001082P02LogP6) / ((1 : Rat) - (q11EdgeS002G001082P02LogY ^ 2))))) + ((q11EdgeS002G001082P02LogUp - q11EdgeS002G001082P02LogDown) / q11EdgeS002G001082P02LogDown)) + ((q11EdgeS002G001082P02LogK : Rat) * L2.hi)) = N3.frac (69940414349059757979492948976462147310759127005207519002113082633225900670016275427762524071787074906489759083085439083453775403632882441392714379064664142439353436406946386051) (54403309442175930234931423026607557774334846322183363007003845811150775686531201018661550099711503984194933966836917640425729053623074557462991049317154816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (54403309442175930234931423026607557774334846322183363007003845811150775686531201018661550099711503984194933966836917640425729053623074557462991049317154816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1413522442231 : Int) * 54403309442175930234931423026607557774334846322183363007003845811150775686531201018661550099711503984194933966836917640425729053623074557462991049317154816000000000000000000000 ≤ (69940414349005033299433075246849925525030790147447762888492548944839589832613455232619816659689544601353618714686268903626277672971309941382810750897606640155631105736534732669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49088348632205919262949870430752762641057275599229980200724991069360578337450044689567547177160440791659854195397006930469684796738737636702289623420808544956075310453195014144 rfl
  have hInt115 : (69940414349005033299433075246849925525030790147447762888492548944839589832613455232619816659689544601353618714686268903626277672971309941382810750897606640155631105736534732669 : Int) * 1099511627776 < ((1413522442231 : Int)+1) * 54403309442175930234931423026607557774334846322183363007003845811150775686531201018661550099711503984194933966836917640425729053623074557462991049317154816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5314960809970010971981552595854795133277570722953382806278854741790197349081156329094002922551063192535079771439910709956044256884336920760701425896346271043924689546804985855 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082P02LogY) * q11EdgeS002G001082P02LogP6) / ((1 : Rat) - (q11EdgeS002G001082P02LogY ^ 2))))) + ((q11EdgeS002G001082P02LogK : Rat) * L2.lo))) = N3.frac (1413522442231) 1099511627776 := root129_rdn_cert (1413522442231 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (54403309442175930234931423026607557774334846322183363007003845811150775686531201018661550099711503984194933966836917640425729053623074557462991049317154816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1413522442234 : Int)-1) * 54403309442175930234931423026607557774334846322183363007003845811150775686531201018661550099711503984194933966836917640425729053623074557462991049317154816000000000000000000000 < (69940414349059757979492948976462147310759127005207519002113082633225900670016275427762524071787074906489759083085439083453775403632882441392714379064664142439353436406946386051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452151800006632380041093267630791297074004186543854682195074995343523938791837943300427247465102567865902011493840374269831547219502848625945120954876096780921680495510552575 rfl
  have hInt119 : (69940414349059757979492948976462147310759127005207519002113082633225900670016275427762524071787074906489759083085439083453775403632882441392714379064664142439353436406946386051 : Int) * 1099511627776 ≤ (1413522442234 : Int) * 54403309442175930234931423026607557774334846322183363007003845811150775686531201018661550099711503984194933966836917640425729053623074557462991049317154816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53951157642169297854890329758976766477260842135639508324808770815807251747739363075361122852246401416329031955343077266155897506403571708837045928362278719219078319504489447424 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082P02LogY) * q11EdgeS002G001082P02LogP6) / ((1 : Rat) - (q11EdgeS002G001082P02LogY ^ 2))))) + ((q11EdgeS002G001082P02LogUp - q11EdgeS002G001082P02LogDown) / q11EdgeS002G001082P02LogDown)) + ((q11EdgeS002G001082P02LogK : Rat) * L2.hi))) = N3.frac (1413522442234) 1099511627776 := root129_rup_cert (1413522442234 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G001082P02LogPositive.lo = N3.frac (1413522442231) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G001082P02LogPositive.hi = N3.frac (706761221117) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1413522442231 : Int) * 1099511627776 = (1413522442231 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082P02LogY) * q11EdgeS002G001082P02LogP6) / ((1 : Rat) - (q11EdgeS002G001082P02LogY ^ 2))))) + ((q11EdgeS002G001082P02LogK : Rat) * L2.lo))) = q11EdgeS002G001082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1413522442234 : Int) * 549755813888 = (706761221117 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G001082P02LogY * q11EdgeS002G001082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082P02LogY) * q11EdgeS002G001082P02LogP6) / ((1 : Rat) - (q11EdgeS002G001082P02LogY ^ 2))))) + ((q11EdgeS002G001082P02LogUp - q11EdgeS002G001082P02LogDown) / q11EdgeS002G001082P02LogDown)) + ((q11EdgeS002G001082P02LogK : Rat) * L2.hi))) = q11EdgeS002G001082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G001082P02LogValue : QI := ⟨((1413522442231 : Rat) / 1099511627776), ((706761221117 : Rat) / 549755813888)⟩
theorem q11EdgeS002G001082P02LogValue_exact : logI q11EdgeS002G001082P02LogArgument = q11EdgeS002G001082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G001082P02LogArgument q11EdgeS002G001082P02LogK q11EdgeS002G001082P02LogPositive q11EdgeS002G001082P02LogValue q11EdgeS002G001082P02LogK_exact q11EdgeS002G001082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P02LogArgument = N3.frac (91129996598623414363664542204928475086267561) (25196267012908894844929516528876464025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25196267012908894844929516528876464025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25196267012908894844929516528876464024999999 rfl
  have hInt7 : (0 : Int) * 25196267012908894844929516528876464025000000 < (91129996598623414363664542204928475086267561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91129996598623414363664542204928475086267560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G001082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082P02LogPositive.lo = N3.frac (1413522442231) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G001082P02LogPositive.hi = N3.frac (706761221117) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G001082P02LogValue.lo = N3.frac (1413522442231) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G001082P02LogValue.hi = N3.frac (706761221117) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1413522442231 : Int) * 1099511627776 = (1413522442231 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G001082P02LogPositive.lo = q11EdgeS002G001082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (706761221117 : Int) * 549755813888 = (706761221117 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G001082P02LogPositive.hi = q11EdgeS002G001082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G001082P02AtanMagnitude : Rat := ((9519263667171006765581 : Rat) / 716669961350000000000)
def q11EdgeS002G001082P02AtanReduced : Rat := ((716669961350000000000 : Rat) / 9519263667171006765581)
def q11EdgeS002G001082P02AtanRatio : Rat := ((716669961350000000000 : Rat) / 9519263667171006765581)
def q11EdgeS002G001082P02AtanDown : Rat := ((82778141601 : Rat) / 1099511627776)
def q11EdgeS002G001082P02AtanUp : Rat := ((41389070801 : Rat) / 549755813888)
def q11EdgeS002G001082P02AtanIndex : Nat := 0
theorem q11EdgeS002G001082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G001082P02AtanArgument = q11EdgeS002G001082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G001082P02AtanArgument = N3.frac (9519263667171006765581) (716669961350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt5 : (0 : Int) * 716669961350000000000 ≤ (9519263667171006765581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9519263667171006765581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G001082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G001082P02AtanMagnitude = N3.frac (9519263667171006765581) (716669961350000000000) := rfl
  have hInt8 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9519263667171006765581 : Int) * 716669961350000000000 = (9519263667171006765581 : Int) * 716669961350000000000 := rfl
  have hBridge11 : q11EdgeS002G001082P02AtanArgument = q11EdgeS002G001082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G001082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G001082P02AtanMagnitude = q11EdgeS002G001082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G001082P02AtanMagnitude = N3.frac (9519263667171006765581) (716669961350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt5 : (1 : Int) * 716669961350000000000 < (9519263667171006765581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8802593705821006765580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G001082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9519263667171006765581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9519263667171006765581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 716669961350000000000 * (9519263667171006765581 : Int) = (716669961350000000000 : Int) * 1 * (9519263667171006765581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G001082P02AtanMagnitude) = N3.frac (716669961350000000000) (9519263667171006765581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G001082P02AtanReduced = N3.frac (716669961350000000000) (9519263667171006765581) := rfl
  have hInt14 : (9519263667171006765581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9519263667171006765581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (716669961350000000000 : Int) * 9519263667171006765581 = (716669961350000000000 : Int) * 9519263667171006765581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G001082P02AtanMagnitude) = q11EdgeS002G001082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G001082P02AtanIndex_exact : atIdx q11EdgeS002G001082P02AtanReduced = q11EdgeS002G001082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G001082P02AtanReduced = N3.frac (716669961350000000000) (9519263667171006765581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9519263667171006765581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9519263667171006765580 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (716669961350000000000 : Int) * 8 < (1 : Int) * 9519263667171006765581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3785903976371006765580 rfl
  have hBridge13 : q11EdgeS002G001082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G001082P02AtanIndex]
theorem q11EdgeS002G001082P02AtanRatio_exact : (q11EdgeS002G001082P02AtanReduced - (q11EdgeS002G001082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G001082P02AtanReduced * ((q11EdgeS002G001082P02AtanIndex : Rat) / 4)) = q11EdgeS002G001082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G001082P02AtanReduced = N3.frac (716669961350000000000) (9519263667171006765581) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G001082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G001082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G001082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G001082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9519263667171006765581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9519263667171006765581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((716669961350000000000 : Int) * 1 - (0 : Int) * 9519263667171006765581) * (9519263667171006765581 : Int) = (716669961350000000000 : Int) * 9519263667171006765581 * 1 := rfl
  have hBridge16 : (q11EdgeS002G001082P02AtanReduced - ((q11EdgeS002G001082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (716669961350000000000) (9519263667171006765581) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9519263667171006765581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (716669961350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9519263667171006765581 * 1 := rfl
  have hBridge22 : (q11EdgeS002G001082P02AtanReduced * ((q11EdgeS002G001082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G001082P02AtanReduced * ((q11EdgeS002G001082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9519263667171006765581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9519263667171006765581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (716669961350000000000 : Int) * 1 * (9519263667171006765581 : Int) = (716669961350000000000 : Int) * 9519263667171006765581 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082P02AtanReduced - ((q11EdgeS002G001082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082P02AtanReduced * ((q11EdgeS002G001082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (716669961350000000000) (9519263667171006765581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G001082P02AtanRatio = N3.frac (716669961350000000000) (9519263667171006765581) := rfl
  have hInt35 : (9519263667171006765581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9519263667171006765581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (716669961350000000000 : Int) * 9519263667171006765581 = (716669961350000000000 : Int) * 9519263667171006765581 := rfl
  have hBridge38 : ((q11EdgeS002G001082P02AtanReduced - ((q11EdgeS002G001082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082P02AtanReduced * ((q11EdgeS002G001082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G001082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G001082P02AtanDown_exact : rdn q11EdgeS002G001082P02AtanRatio = q11EdgeS002G001082P02AtanDown := by
  have hBridge1 : q11EdgeS002G001082P02AtanRatio = N3.frac (716669961350000000000) (9519263667171006765581) := rfl
  have hInt2 : 0 < (9519263667171006765581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (82778141601 : Int) * 9519263667171006765581 ≤ (716669961350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3765373334606968964819 rfl
  have hInt4 : (716669961350000000000 : Int) * 1099511627776 < ((82778141601 : Int)+1) * 9519263667171006765581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5753890332564037800761 rfl
  have hBridge5 : (rdn q11EdgeS002G001082P02AtanRatio) = N3.frac (82778141601) 1099511627776 := root129_rdn_cert (82778141601 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082P02AtanDown = N3.frac (82778141601) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82778141601 : Int) * 1099511627776 = (82778141601 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G001082P02AtanRatio) = q11EdgeS002G001082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G001082P02AtanUp_exact : rup q11EdgeS002G001082P02AtanRatio = q11EdgeS002G001082P02AtanUp := by
  have hBridge1 : q11EdgeS002G001082P02AtanRatio = N3.frac (716669961350000000000) (9519263667171006765581) := rfl
  have hInt2 : 0 < (9519263667171006765581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((82778141602 : Int)-1) * 9519263667171006765581 < (716669961350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765373334606968964818 rfl
  have hInt4 : (716669961350000000000 : Int) * 1099511627776 ≤ (82778141602 : Int) * 9519263667171006765581 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5753890332564037800762 rfl
  have hBridge5 : (rup q11EdgeS002G001082P02AtanRatio) = N3.frac (82778141602) 1099511627776 := root129_rup_cert (82778141602 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082P02AtanUp = N3.frac (41389070801) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82778141602 : Int) * 549755813888 = (41389070801 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G001082P02AtanRatio) = q11EdgeS002G001082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G001082P02AtanH0 : Rat := ((992294245785475342891359918041838028370516755890427859894995674130801233592078786125570852898850229464691485965169155436317 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G001082P02AtanH1 : Rat := ((819569604915747523981389252604249870498056509094193220992094422835174990408638338019222324110087529 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G001082P02AtanH2 : Rat := ((135498841655908703687129064154824732949665947769567445856558623506737451677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G001082P02AtanH3 : Rat := ((16005973942808619512122432539487965346401276366215 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G001082P02AtanH4 : Rat := ((13236514029218684060179127 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G001082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082P02AtanP1 : Rat := ((6852220726915206843201 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G001082P02AtanP2 : Rat := ((46952928890366365675955452333693939799926401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G001082P02AtanP3 : Rat := ((321731832531944234446870183684281072477476037298382300991347249601 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G001082P02AtanP4 : Rat := ((2204577531383800515161880496271950508404011366931629777396455368573408959449325016812801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G001082P02AtanP5 : Rat := ((15106251854639637793731336356321047192616066944027846849489575565641742186931916983523760442281005853576616001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G001082P02AtanP6 : Rat := ((103511372064363010423822770287107309416647635377699788127862485086791967135631770730028777594059014149561568326010293891467394659201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G001082P02AtanH6_exact : hsum (-q11EdgeS002G001082P02AtanDown ^ 2) 6 0 = q11EdgeS002G001082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G001082P02AtanDown = N3.frac (82778141601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82778141601 : Int) * (82778141601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6852220726915206843201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanDown) = N3.frac (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P02AtanDown ^ 2) = (q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanDown) := pow_two q11EdgeS002G001082P02AtanDown
  have hBridge8 : (q11EdgeS002G001082P02AtanDown ^ 2) = N3.frac (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P02AtanDown ^ 2)) = N3.frac (-6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G001082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G001082P02AtanH5_exact : hsum (-q11EdgeS002G001082P02AtanDown ^ 2) 5 1 = q11EdgeS002G001082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G001082P02AtanDown = N3.frac (82778141601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82778141601 : Int) * (82778141601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6852220726915206843201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanDown) = N3.frac (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P02AtanDown ^ 2) = (q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanDown) := pow_two q11EdgeS002G001082P02AtanDown
  have hBridge8 : (q11EdgeS002G001082P02AtanDown ^ 2) = N3.frac (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P02AtanDown ^ 2)) = N3.frac (-6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6852220726915206843201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P02AtanDown ^ 2)) * q11EdgeS002G001082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082P02AtanDown ^ 2)) * q11EdgeS002G001082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082P02AtanDown ^ 2)) * q11EdgeS002G001082P02AtanH6)) = q11EdgeS002G001082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P02AtanDown ^ 2) 5 0 q11EdgeS002G001082P02AtanH6 q11EdgeS002G001082P02AtanH5 q11EdgeS002G001082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cddd1cee4b7adfce : q11EdgeS002G001082P02AtanH4 = N3.frac (13236514029218684060179127) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G001082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P02AtanH4_exact : hsum (-q11EdgeS002G001082P02AtanDown ^ 2) 4 2 = q11EdgeS002G001082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G001082P02AtanDown = N3.frac (82778141601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82778141601 : Int) * (82778141601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6852220726915206843201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanDown) = N3.frac (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P02AtanDown ^ 2) = (q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanDown) := pow_two q11EdgeS002G001082P02AtanDown
  have hBridge8 : (q11EdgeS002G001082P02AtanDown ^ 2) = N3.frac (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P02AtanDown ^ 2)) = N3.frac (-6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P02AtanH4 = N3.frac (13236514029218684060179127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cddd1cee4b7adfce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6852220726915206843201 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6852220726915206843201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P02AtanDown ^ 2)) * q11EdgeS002G001082P02AtanH5) = N3.frac (-6852220726915206843201) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6852220726915206843201 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13236514029218684060179127 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082P02AtanDown ^ 2)) * q11EdgeS002G001082P02AtanH5)) = N3.frac (13236514029218684060179127) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13236514029218684060179127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13236514029218684060179127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082P02AtanDown ^ 2)) * q11EdgeS002G001082P02AtanH5)) = q11EdgeS002G001082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P02AtanDown ^ 2) 4 1 q11EdgeS002G001082P02AtanH5 q11EdgeS002G001082P02AtanH4 q11EdgeS002G001082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f5d19fc8a518eacc : q11EdgeS002G001082P02AtanH3 = N3.frac (16005973942808619512122432539487965346401276366215) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G001082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P02AtanH3_exact : hsum (-q11EdgeS002G001082P02AtanDown ^ 2) 3 3 = q11EdgeS002G001082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G001082P02AtanDown = N3.frac (82778141601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82778141601 : Int) * (82778141601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6852220726915206843201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanDown) = N3.frac (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P02AtanDown ^ 2) = (q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanDown) := pow_two q11EdgeS002G001082P02AtanDown
  have hBridge8 : (q11EdgeS002G001082P02AtanDown ^ 2) = N3.frac (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P02AtanDown ^ 2)) = N3.frac (-6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P02AtanH3 = N3.frac (16005973942808619512122432539487965346401276366215) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f5d19fc8a518eacc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P02AtanH4 = N3.frac (13236514029218684060179127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cddd1cee4b7adfce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6852220726915206843201 : Int) * (13236514029218684060179127 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-10077723975901798302585802913021124259140229503 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P02AtanDown ^ 2)) * q11EdgeS002G001082P02AtanH4) = N3.frac (-10077723975901798302585802913021124259140229503) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-10077723975901798302585802913021124259140229503 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16005973942808619512122432539487965346401276366215 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082P02AtanDown ^ 2)) * q11EdgeS002G001082P02AtanH4)) = N3.frac (16005973942808619512122432539487965346401276366215) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16005973942808619512122432539487965346401276366215 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16005973942808619512122432539487965346401276366215 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082P02AtanDown ^ 2)) * q11EdgeS002G001082P02AtanH4)) = q11EdgeS002G001082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P02AtanDown ^ 2) 3 2 q11EdgeS002G001082P02AtanH4 q11EdgeS002G001082P02AtanH3 q11EdgeS002G001082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0235f44f29cb5571 : q11EdgeS002G001082P02AtanH2 = N3.frac (135498841655908703687129064154824732949665947769567445856558623506737451677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G001082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P02AtanH2_exact : hsum (-q11EdgeS002G001082P02AtanDown ^ 2) 2 4 = q11EdgeS002G001082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G001082P02AtanDown = N3.frac (82778141601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82778141601 : Int) * (82778141601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6852220726915206843201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanDown) = N3.frac (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P02AtanDown ^ 2) = (q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanDown) := pow_two q11EdgeS002G001082P02AtanDown
  have hBridge8 : (q11EdgeS002G001082P02AtanDown ^ 2) = N3.frac (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P02AtanDown ^ 2)) = N3.frac (-6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P02AtanH2 = N3.frac (135498841655908703687129064154824732949665947769567445856558623506737451677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0235f44f29cb5571
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P02AtanH3 = N3.frac (16005973942808619512122432539487965346401276366215) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f5d19fc8a518eacc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6852220726915206843201 : Int) * (16005973942808619512122432539487965346401276366215 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-109676466405377938156968680475998553810062457971042783761010798558854215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P02AtanDown ^ 2)) * q11EdgeS002G001082P02AtanH3) = N3.frac (-109676466405377938156968680475998553810062457971042783761010798558854215) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-109676466405377938156968680475998553810062457971042783761010798558854215 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135498841655908703687129064154824732949665947769567445856558623506737451677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082P02AtanDown ^ 2)) * q11EdgeS002G001082P02AtanH3)) = N3.frac (135498841655908703687129064154824732949665947769567445856558623506737451677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135498841655908703687129064154824732949665947769567445856558623506737451677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135498841655908703687129064154824732949665947769567445856558623506737451677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082P02AtanDown ^ 2)) * q11EdgeS002G001082P02AtanH3)) = q11EdgeS002G001082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P02AtanDown ^ 2) 2 3 q11EdgeS002G001082P02AtanH3 q11EdgeS002G001082P02AtanH2 q11EdgeS002G001082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7f0ecb93cd8f91bc : q11EdgeS002G001082P02AtanH1 = N3.frac (819569604915747523981389252604249870498056509094193220992094422835174990408638338019222324110087529) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G001082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P02AtanH1_exact : hsum (-q11EdgeS002G001082P02AtanDown ^ 2) 1 5 = q11EdgeS002G001082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G001082P02AtanDown = N3.frac (82778141601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82778141601 : Int) * (82778141601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6852220726915206843201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanDown) = N3.frac (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P02AtanDown ^ 2) = (q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanDown) := pow_two q11EdgeS002G001082P02AtanDown
  have hBridge8 : (q11EdgeS002G001082P02AtanDown ^ 2) = N3.frac (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P02AtanDown ^ 2)) = N3.frac (-6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P02AtanH1 = N3.frac (819569604915747523981389252604249870498056509094193220992094422835174990408638338019222324110087529) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7f0ecb93cd8f91bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P02AtanH2 = N3.frac (135498841655908703687129064154824732949665947769567445856558623506737451677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0235f44f29cb5571
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6852220726915206843201 : Int) * (135498841655908703687129064154824732949665947769567445856558623506737451677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-928467971267619246898034757009231207994910671039365145838865392126534672302757913206026453498077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P02AtanDown ^ 2)) * q11EdgeS002G001082P02AtanH2) = N3.frac (-928467971267619246898034757009231207994910671039365145838865392126534672302757913206026453498077) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-928467971267619246898034757009231207994910671039365145838865392126534672302757913206026453498077 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819569604915747523981389252604249870498056509094193220992094422835174990408638338019222324110087529 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082P02AtanDown ^ 2)) * q11EdgeS002G001082P02AtanH2)) = N3.frac (819569604915747523981389252604249870498056509094193220992094422835174990408638338019222324110087529) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819569604915747523981389252604249870498056509094193220992094422835174990408638338019222324110087529 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819569604915747523981389252604249870498056509094193220992094422835174990408638338019222324110087529 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082P02AtanDown ^ 2)) * q11EdgeS002G001082P02AtanH2)) = q11EdgeS002G001082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P02AtanDown ^ 2) 1 4 q11EdgeS002G001082P02AtanH2 q11EdgeS002G001082P02AtanH1 q11EdgeS002G001082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9a5021319aeddd20 : q11EdgeS002G001082P02AtanH0 = N3.frac (992294245785475342891359918041838028370516755890427859894995674130801233592078786125570852898850229464691485965169155436317) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G001082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P02AtanH0_exact : hsum (-q11EdgeS002G001082P02AtanDown ^ 2) 0 6 = q11EdgeS002G001082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G001082P02AtanDown = N3.frac (82778141601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82778141601 : Int) * (82778141601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6852220726915206843201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanDown) = N3.frac (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P02AtanDown ^ 2) = (q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanDown) := pow_two q11EdgeS002G001082P02AtanDown
  have hBridge8 : (q11EdgeS002G001082P02AtanDown ^ 2) = N3.frac (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P02AtanDown ^ 2)) = N3.frac (-6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P02AtanH0 = N3.frac (992294245785475342891359918041838028370516755890427859894995674130801233592078786125570852898850229464691485965169155436317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9a5021319aeddd20
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P02AtanH1 = N3.frac (819569604915747523981389252604249870498056509094193220992094422835174990408638338019222324110087529) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7f0ecb93cd8f91bc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6852220726915206843201 : Int) * (819569604915747523981389252604249870498056509094193220992094422835174990408638338019222324110087529 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1871957277984464126168963179321543246419974348823192544808178137348100884405073806842608114002835638131235244338629513443 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P02AtanDown ^ 2)) * q11EdgeS002G001082P02AtanH1) = N3.frac (-1871957277984464126168963179321543246419974348823192544808178137348100884405073806842608114002835638131235244338629513443) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1871957277984464126168963179321543246419974348823192544808178137348100884405073806842608114002835638131235244338629513443 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992294245785475342891359918041838028370516755890427859894995674130801233592078786125570852898850229464691485965169155436317 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082P02AtanDown ^ 2)) * q11EdgeS002G001082P02AtanH1)) = N3.frac (992294245785475342891359918041838028370516755890427859894995674130801233592078786125570852898850229464691485965169155436317) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992294245785475342891359918041838028370516755890427859894995674130801233592078786125570852898850229464691485965169155436317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992294245785475342891359918041838028370516755890427859894995674130801233592078786125570852898850229464691485965169155436317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082P02AtanDown ^ 2)) * q11EdgeS002G001082P02AtanH1)) = q11EdgeS002G001082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P02AtanDown ^ 2) 0 5 q11EdgeS002G001082P02AtanH1 q11EdgeS002G001082P02AtanH0 q11EdgeS002G001082P02AtanH1_exact hBridge33
theorem q11EdgeS002G001082P02AtanP0_exact : (q11EdgeS002G001082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G001082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G001082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_224b6a013fa3af70 : q11EdgeS002G001082P02AtanP1 = N3.frac (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G001082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P02AtanP1_exact : (q11EdgeS002G001082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G001082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G001082P02AtanP1 = N3.frac (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_224b6a013fa3af70
  have hBridge2 : q11EdgeS002G001082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082P02AtanDown = N3.frac (82778141601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82778141601 : Int) * (82778141601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6852220726915206843201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanDown) = N3.frac (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P02AtanDown ^ 2) = (q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanDown) := pow_two q11EdgeS002G001082P02AtanDown
  have hBridge10 : (q11EdgeS002G001082P02AtanDown ^ 2) = N3.frac (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6852220726915206843201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6852220726915206843201 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P02AtanP0 * (q11EdgeS002G001082P02AtanDown ^ 2)) = N3.frac (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6852220726915206843201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6852220726915206843201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P02AtanP0 * (q11EdgeS002G001082P02AtanDown ^ 2)) = q11EdgeS002G001082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P02AtanDown ^ 2) 0 q11EdgeS002G001082P02AtanP0 q11EdgeS002G001082P02AtanP1 q11EdgeS002G001082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_51b63e21ced51b35 : q11EdgeS002G001082P02AtanP2 = N3.frac (46952928890366365675955452333693939799926401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G001082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P02AtanP2_exact : (q11EdgeS002G001082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G001082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G001082P02AtanP2 = N3.frac (46952928890366365675955452333693939799926401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_51b63e21ced51b35
  have hBridge2 : q11EdgeS002G001082P02AtanP1 = N3.frac (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_224b6a013fa3af70
  have hBridge3 : q11EdgeS002G001082P02AtanDown = N3.frac (82778141601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82778141601 : Int) * (82778141601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6852220726915206843201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanDown) = N3.frac (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P02AtanDown ^ 2) = (q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanDown) := pow_two q11EdgeS002G001082P02AtanDown
  have hBridge10 : (q11EdgeS002G001082P02AtanDown ^ 2) = N3.frac (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6852220726915206843201 : Int) * (6852220726915206843201 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (46952928890366365675955452333693939799926401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P02AtanP1 * (q11EdgeS002G001082P02AtanDown ^ 2)) = N3.frac (46952928890366365675955452333693939799926401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46952928890366365675955452333693939799926401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (46952928890366365675955452333693939799926401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P02AtanP1 * (q11EdgeS002G001082P02AtanDown ^ 2)) = q11EdgeS002G001082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P02AtanDown ^ 2) 1 q11EdgeS002G001082P02AtanP1 q11EdgeS002G001082P02AtanP2 q11EdgeS002G001082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3af7c566d2e42733 : q11EdgeS002G001082P02AtanP3 = N3.frac (321731832531944234446870183684281072477476037298382300991347249601) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G001082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P02AtanP3_exact : (q11EdgeS002G001082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G001082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G001082P02AtanP3 = N3.frac (321731832531944234446870183684281072477476037298382300991347249601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3af7c566d2e42733
  have hBridge2 : q11EdgeS002G001082P02AtanP2 = N3.frac (46952928890366365675955452333693939799926401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_51b63e21ced51b35
  have hBridge3 : q11EdgeS002G001082P02AtanDown = N3.frac (82778141601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82778141601 : Int) * (82778141601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6852220726915206843201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanDown) = N3.frac (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P02AtanDown ^ 2) = (q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanDown) := pow_two q11EdgeS002G001082P02AtanDown
  have hBridge10 : (q11EdgeS002G001082P02AtanDown ^ 2) = N3.frac (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46952928890366365675955452333693939799926401 : Int) * (6852220726915206843201 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (321731832531944234446870183684281072477476037298382300991347249601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P02AtanP2 * (q11EdgeS002G001082P02AtanDown ^ 2)) = N3.frac (321731832531944234446870183684281072477476037298382300991347249601) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (321731832531944234446870183684281072477476037298382300991347249601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (321731832531944234446870183684281072477476037298382300991347249601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P02AtanP2 * (q11EdgeS002G001082P02AtanDown ^ 2)) = q11EdgeS002G001082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P02AtanDown ^ 2) 2 q11EdgeS002G001082P02AtanP2 q11EdgeS002G001082P02AtanP3 q11EdgeS002G001082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f0786db213c51321 : q11EdgeS002G001082P02AtanP4 = N3.frac (2204577531383800515161880496271950508404011366931629777396455368573408959449325016812801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G001082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P02AtanP4_exact : (q11EdgeS002G001082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G001082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G001082P02AtanP4 = N3.frac (2204577531383800515161880496271950508404011366931629777396455368573408959449325016812801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f0786db213c51321
  have hBridge2 : q11EdgeS002G001082P02AtanP3 = N3.frac (321731832531944234446870183684281072477476037298382300991347249601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3af7c566d2e42733
  have hBridge3 : q11EdgeS002G001082P02AtanDown = N3.frac (82778141601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82778141601 : Int) * (82778141601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6852220726915206843201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanDown) = N3.frac (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P02AtanDown ^ 2) = (q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanDown) := pow_two q11EdgeS002G001082P02AtanDown
  have hBridge10 : (q11EdgeS002G001082P02AtanDown ^ 2) = N3.frac (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (321731832531944234446870183684281072477476037298382300991347249601 : Int) * (6852220726915206843201 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2204577531383800515161880496271950508404011366931629777396455368573408959449325016812801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P02AtanP3 * (q11EdgeS002G001082P02AtanDown ^ 2)) = N3.frac (2204577531383800515161880496271950508404011366931629777396455368573408959449325016812801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2204577531383800515161880496271950508404011366931629777396455368573408959449325016812801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2204577531383800515161880496271950508404011366931629777396455368573408959449325016812801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P02AtanP3 * (q11EdgeS002G001082P02AtanDown ^ 2)) = q11EdgeS002G001082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P02AtanDown ^ 2) 3 q11EdgeS002G001082P02AtanP3 q11EdgeS002G001082P02AtanP4 q11EdgeS002G001082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bc5b69237de4e9ca : q11EdgeS002G001082P02AtanP5 = N3.frac (15106251854639637793731336356321047192616066944027846849489575565641742186931916983523760442281005853576616001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G001082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P02AtanP5_exact : (q11EdgeS002G001082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G001082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G001082P02AtanP5 = N3.frac (15106251854639637793731336356321047192616066944027846849489575565641742186931916983523760442281005853576616001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bc5b69237de4e9ca
  have hBridge2 : q11EdgeS002G001082P02AtanP4 = N3.frac (2204577531383800515161880496271950508404011366931629777396455368573408959449325016812801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f0786db213c51321
  have hBridge3 : q11EdgeS002G001082P02AtanDown = N3.frac (82778141601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82778141601 : Int) * (82778141601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6852220726915206843201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanDown) = N3.frac (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P02AtanDown ^ 2) = (q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanDown) := pow_two q11EdgeS002G001082P02AtanDown
  have hBridge10 : (q11EdgeS002G001082P02AtanDown ^ 2) = N3.frac (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2204577531383800515161880496271950508404011366931629777396455368573408959449325016812801 : Int) * (6852220726915206843201 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (15106251854639637793731336356321047192616066944027846849489575565641742186931916983523760442281005853576616001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P02AtanP4 * (q11EdgeS002G001082P02AtanDown ^ 2)) = N3.frac (15106251854639637793731336356321047192616066944027846849489575565641742186931916983523760442281005853576616001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15106251854639637793731336356321047192616066944027846849489575565641742186931916983523760442281005853576616001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (15106251854639637793731336356321047192616066944027846849489575565641742186931916983523760442281005853576616001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P02AtanP4 * (q11EdgeS002G001082P02AtanDown ^ 2)) = q11EdgeS002G001082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P02AtanDown ^ 2) 4 q11EdgeS002G001082P02AtanP4 q11EdgeS002G001082P02AtanP5 q11EdgeS002G001082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2053c44377769f9d : q11EdgeS002G001082P02AtanP6 = N3.frac (103511372064363010423822770287107309416647635377699788127862485086791967135631770730028777594059014149561568326010293891467394659201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G001082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P02AtanP6_exact : (q11EdgeS002G001082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G001082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G001082P02AtanP6 = N3.frac (103511372064363010423822770287107309416647635377699788127862485086791967135631770730028777594059014149561568326010293891467394659201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2053c44377769f9d
  have hBridge2 : q11EdgeS002G001082P02AtanP5 = N3.frac (15106251854639637793731336356321047192616066944027846849489575565641742186931916983523760442281005853576616001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bc5b69237de4e9ca
  have hBridge3 : q11EdgeS002G001082P02AtanDown = N3.frac (82778141601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82778141601 : Int) * (82778141601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6852220726915206843201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanDown) = N3.frac (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P02AtanDown ^ 2) = (q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanDown) := pow_two q11EdgeS002G001082P02AtanDown
  have hBridge10 : (q11EdgeS002G001082P02AtanDown ^ 2) = N3.frac (6852220726915206843201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15106251854639637793731336356321047192616066944027846849489575565641742186931916983523760442281005853576616001 : Int) * (6852220726915206843201 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (103511372064363010423822770287107309416647635377699788127862485086791967135631770730028777594059014149561568326010293891467394659201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P02AtanP5 * (q11EdgeS002G001082P02AtanDown ^ 2)) = N3.frac (103511372064363010423822770287107309416647635377699788127862485086791967135631770730028777594059014149561568326010293891467394659201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103511372064363010423822770287107309416647635377699788127862485086791967135631770730028777594059014149561568326010293891467394659201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (103511372064363010423822770287107309416647635377699788127862485086791967135631770730028777594059014149561568326010293891467394659201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P02AtanP5 * (q11EdgeS002G001082P02AtanDown ^ 2)) = q11EdgeS002G001082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P02AtanDown ^ 2) 5 q11EdgeS002G001082P02AtanP5 q11EdgeS002G001082P02AtanP6 q11EdgeS002G001082P02AtanP5_exact hBridge19
def q11EdgeS002G001082P02AtanSeries : QI := ⟨((1290919468411599520685842007732964316122992449277156877097828810171443925074566396712509692078850773035590201415907606823480748053278109934952574984027274524511 : Rat) / (5005 * 2 ^ 520)), ((1290919468427230469909014373231490512235140213420926962303441363910132078900094039331800013659672270292179732915503150223716505950681958318484408748452207872161 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G001082P02AtanShifted : QI := ⟨((1290919468411599520685842007732964316122992449277156877097828810171443925074566396712509692078850773035590201415907606823480748053278109934952574984027274524511 : Rat) / (5005 * 2 ^ 520)), ((1290919468427230469909014373231490512235140213420926962303441363910132078900094039331800013659672270292179732915503150223716505950681958318484408748452207872161 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G001082P02AtanPositive : QI := ⟨((490074842467364981035131297980928348782043684858166367346247397813880651983818331499886016377801938294506748620638783160802113309951152360427925892567976985195031551637749923 : Rat) / (95462799072265625 * 2 ^ 520)), ((490074842467663117733073424182956822639367499210054566538994444531175941266818817237731426355964411374355477925970432817467708898514875974543093942175661842627489142293888861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G001082P02AtanValue : QI := ⟨((822243275507 : Rat) / 549755813888), ((205560818877 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_ac0852472b55b68d : q11EdgeS002G001082P02AtanSeries.lo = N3.frac (1290919468411599520685842007732964316122992449277156877097828810171443925074566396712509692078850773035590201415907606823480748053278109934952574984027274524511) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c14576a9f8adbb7 : q11EdgeS002G001082P02AtanSeries.hi = N3.frac (1290919468427230469909014373231490512235140213420926962303441363910132078900094039331800013659672270292179732915503150223716505950681958318484408748452207872161) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P02AtanSeries_exact : atser q11EdgeS002G001082P02AtanRatio = q11EdgeS002G001082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G001082P02AtanRatio q11EdgeS002G001082P02AtanDown q11EdgeS002G001082P02AtanUp q11EdgeS002G001082P02AtanH0 q11EdgeS002G001082P02AtanP6 q11EdgeS002G001082P02AtanSeries
    q11EdgeS002G001082P02AtanDown_exact q11EdgeS002G001082P02AtanUp_exact q11EdgeS002G001082P02AtanH0_exact q11EdgeS002G001082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P02AtanDown = N3.frac (82778141601) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G001082P02AtanUp = N3.frac (41389070801) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G001082P02AtanH0 = N3.frac (992294245785475342891359918041838028370516755890427859894995674130801233592078786125570852898850229464691485965169155436317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9a5021319aeddd20
  have hBridge7 : q11EdgeS002G001082P02AtanP6 = N3.frac (103511372064363010423822770287107309416647635377699788127862485086791967135631770730028777594059014149561568326010293891467394659201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2053c44377769f9d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (82778141601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82778141601 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G001082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (82778141601 : Int) * (992294245785475342891359918041838028370516755890427859894995674130801233592078786125570852898850229464691485965169155436317 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (82140273587487575402955020055123022954761291312640988226863340904481917109870575629850698228219365624719574255003876502625027563923517 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanH0) = N3.frac (82140273587487575402955020055123022954761291312640988226863340904481917109870575629850698228219365624719574255003876502625027563923517) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (82778141601 : Int) * (103511372064363010423822770287107309416647635377699788127862485086791967135631770730028777594059014149561568326010293891467394659201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (8568479014057636962729840302554264283573378668017050179315899483970216230382665090084689294485953169622870094958116639131513320773891515520801 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanP6) = N3.frac (8568479014057636962729840302554264283573378668017050179315899483970216230382665090084689294485953169622870094958116639131513320773891515520801) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8568479014057636962729840302554264283573378668017050179315899483970216230382665090084689294485953169622870094958116639131513320773891515520801 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (8568479014057636962729840302554264283573378668017050179315899483970216230382665090084689294485953169622870094958116639131513320773891515520801 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanP6) / (13 : Rat)) = N3.frac (8568479014057636962729840302554264283573378668017050179315899483970216230382665090084689294485953169622870094958116639131513320773891515520801) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((82140273587487575402955020055123022954761291312640988226863340904481917109870575629850698228219365624719574255003876502625027563923517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (8568479014057636962729840302554264283573378668017050179315899483970216230382665090084689294485953169622870094958116639131513320773891515520801 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1290919468411599520685842007732964316122992449277156877097828810171443925074566396712509692078850773035590201415907606823480748053278109934952574984027274524511 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanH0) - ((q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanP6) / (13 : Rat))) = N3.frac (1290919468411599520685842007732964316122992449277156877097828810171443925074566396712509692078850773035590201415907606823480748053278109934952574984027274524511) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((82140273587487575402955020055123022954761291312640988226863340904481917109870575629850698228219365624719574255003876502625027563923517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (8568479014057636962729840302554264283573378668017050179315899483970216230382665090084689294485953169622870094958116639131513320773891515520801 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1290919468411606118414682832113425618100025416060655228599403183300081998317169053779007086730970138246346955599848216433453865803090241200209570880494225541281 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanH0) + ((q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanP6) / (13 : Rat))) = N3.frac (1290919468411606118414682832113425618100025416060655228599403183300081998317169053779007086730970138246346955599848216433453865803090241200209570880494225541281) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((41389070801 : Int) * 1099511627776 - (82778141601 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G001082P02AtanUp - q11EdgeS002G001082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1290919468411606118414682832113425618100025416060655228599403183300081998317169053779007086730970138246346955599848216433453865803090241200209570880494225541281 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1290919468427230469909014373231490512235140213420926962303441363910132078900094039331800013659672270292179732915503150223716505950681958318484408748452207872161 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanH0) + ((q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G001082P02AtanUp - q11EdgeS002G001082P02AtanDown)) = N3.frac (1290919468427230469909014373231490512235140213420926962303441363910132078900094039331800013659672270292179732915503150223716505950681958318484408748452207872161) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G001082P02AtanSeries.lo = N3.frac (1290919468411599520685842007732964316122992449277156877097828810171443925074566396712509692078850773035590201415907606823480748053278109934952574984027274524511) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac0852472b55b68d
  have hBridge52 : q11EdgeS002G001082P02AtanSeries.hi = N3.frac (1290919468427230469909014373231490512235140213420926962303441363910132078900094039331800013659672270292179732915503150223716505950681958318484408748452207872161) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c14576a9f8adbb7
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1290919468411599520685842007732964316122992449277156877097828810171443925074566396712509692078850773035590201415907606823480748053278109934952574984027274524511 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1290919468411599520685842007732964316122992449277156877097828810171443925074566396712509692078850773035590201415907606823480748053278109934952574984027274524511 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanH0) - ((q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanP6) / (13 : Rat))) = q11EdgeS002G001082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1290919468427230469909014373231490512235140213420926962303441363910132078900094039331800013659672270292179732915503150223716505950681958318484408748452207872161 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1290919468427230469909014373231490512235140213420926962303441363910132078900094039331800013659672270292179732915503150223716505950681958318484408748452207872161 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanH0) + ((q11EdgeS002G001082P02AtanDown * q11EdgeS002G001082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G001082P02AtanUp - q11EdgeS002G001082P02AtanDown)) = q11EdgeS002G001082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3e1eec51f0602515 : q11EdgeS002G001082P02AtanShifted.lo = N3.frac (1290919468411599520685842007732964316122992449277156877097828810171443925074566396712509692078850773035590201415907606823480748053278109934952574984027274524511) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d487072b48ac592f : q11EdgeS002G001082P02AtanShifted.hi = N3.frac (1290919468427230469909014373231490512235140213420926962303441363910132078900094039331800013659672270292179732915503150223716505950681958318484408748452207872161) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P02AtanShifted_exact : atanS q11EdgeS002G001082P02AtanReduced = q11EdgeS002G001082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G001082P02AtanReduced q11EdgeS002G001082P02AtanRatio q11EdgeS002G001082P02AtanIndex q11EdgeS002G001082P02AtanSeries q11EdgeS002G001082P02AtanShifted
    q11EdgeS002G001082P02AtanIndex_exact q11EdgeS002G001082P02AtanRatio_exact q11EdgeS002G001082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P02AtanSeries.lo = N3.frac (1290919468411599520685842007732964316122992449277156877097828810171443925074566396712509692078850773035590201415907606823480748053278109934952574984027274524511) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac0852472b55b68d
  have hBridge5 : q11EdgeS002G001082P02AtanSeries.hi = N3.frac (1290919468427230469909014373231490512235140213420926962303441363910132078900094039331800013659672270292179732915503150223716505950681958318484408748452207872161) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c14576a9f8adbb7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1290919468411599520685842007732964316122992449277156877097828810171443925074566396712509692078850773035590201415907606823480748053278109934952574984027274524511 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1290919468411599520685842007732964316122992449277156877097828810171443925074566396712509692078850773035590201415907606823480748053278109934952574984027274524511 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G001082P02AtanSeries.lo) = N3.frac (1290919468411599520685842007732964316122992449277156877097828810171443925074566396712509692078850773035590201415907606823480748053278109934952574984027274524511) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1290919468427230469909014373231490512235140213420926962303441363910132078900094039331800013659672270292179732915503150223716505950681958318484408748452207872161 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1290919468427230469909014373231490512235140213420926962303441363910132078900094039331800013659672270292179732915503150223716505950681958318484408748452207872161 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G001082P02AtanSeries.hi) = N3.frac (1290919468427230469909014373231490512235140213420926962303441363910132078900094039331800013659672270292179732915503150223716505950681958318484408748452207872161) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G001082P02AtanShifted.lo = N3.frac (1290919468411599520685842007732964316122992449277156877097828810171443925074566396712509692078850773035590201415907606823480748053278109934952574984027274524511) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e1eec51f0602515
  have hBridge17 : q11EdgeS002G001082P02AtanShifted.hi = N3.frac (1290919468427230469909014373231490512235140213420926962303441363910132078900094039331800013659672270292179732915503150223716505950681958318484408748452207872161) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d487072b48ac592f
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1290919468411599520685842007732964316122992449277156877097828810171443925074566396712509692078850773035590201415907606823480748053278109934952574984027274524511 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1290919468411599520685842007732964316122992449277156877097828810171443925074566396712509692078850773035590201415907606823480748053278109934952574984027274524511 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G001082P02AtanSeries.lo) = q11EdgeS002G001082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1290919468427230469909014373231490512235140213420926962303441363910132078900094039331800013659672270292179732915503150223716505950681958318484408748452207872161 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1290919468427230469909014373231490512235140213420926962303441363910132078900094039331800013659672270292179732915503150223716505950681958318484408748452207872161 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G001082P02AtanSeries.hi) = q11EdgeS002G001082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G001082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_01fa31fe02be7991 : q11EdgeS002G001082P02AtanPositive.lo = N3.frac (490074842467364981035131297980928348782043684858166367346247397813880651983818331499886016377801938294506748620638783160802113309951152360427925892567976985195031551637749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0e49eae757061ccb : q11EdgeS002G001082P02AtanPositive.hi = N3.frac (490074842467663117733073424182956822639367499210054566538994444531175941266818817237731426355964411374355477925970432817467708898514875974543093942175661842627489142293888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P02AtanPositive_exact : atanP q11EdgeS002G001082P02AtanMagnitude = q11EdgeS002G001082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G001082P02AtanMagnitude q11EdgeS002G001082P02AtanReduced q11EdgeS002G001082P02AtanShifted q11EdgeS002G001082P02AtanPositive
    q11EdgeS002G001082P02AtanReduced_exact q11EdgeS002G001082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P02AtanMagnitude = N3.frac (9519263667171006765581) (716669961350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt7 : (1 : Int) * 716669961350000000000 < (9519263667171006765581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8802593705821006765580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G001082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G001082P02AtanShifted.lo = N3.frac (1290919468411599520685842007732964316122992449277156877097828810171443925074566396712509692078850773035590201415907606823480748053278109934952574984027274524511) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e1eec51f0602515
  have hBridge24 : q11EdgeS002G001082P02AtanShifted.hi = N3.frac (1290919468427230469909014373231490512235140213420926962303441363910132078900094039331800013659672270292179732915503150223716505950681958318484408748452207872161) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d487072b48ac592f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1290919468427230469909014373231490512235140213420926962303441363910132078900094039331800013659672270292179732915503150223716505950681958318484408748452207872161 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (490074842467364981035131297980928348782043684858166367346247397813880651983818331499886016377801938294506748620638783160802113309951152360427925892567976985195031551637749923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082P02AtanShifted.hi) = N3.frac (490074842467364981035131297980928348782043684858166367346247397813880651983818331499886016377801938294506748620638783160802113309951152360427925892567976985195031551637749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1290919468411599520685842007732964316122992449277156877097828810171443925074566396712509692078850773035590201415907606823480748053278109934952574984027274524511 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (490074842467663117733073424182956822639367499210054566538994444531175941266818817237731426355964411374355477925970432817467708898514875974543093942175661842627489142293888861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082P02AtanShifted.lo) = N3.frac (490074842467663117733073424182956822639367499210054566538994444531175941266818817237731426355964411374355477925970432817467708898514875974543093942175661842627489142293888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G001082P02AtanPositive.lo = N3.frac (490074842467364981035131297980928348782043684858166367346247397813880651983818331499886016377801938294506748620638783160802113309951152360427925892567976985195031551637749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01fa31fe02be7991
  have hBridge46 : q11EdgeS002G001082P02AtanPositive.hi = N3.frac (490074842467663117733073424182956822639367499210054566538994444531175941266818817237731426355964411374355477925970432817467708898514875974543093942175661842627489142293888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e49eae757061ccb
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (490074842467364981035131297980928348782043684858166367346247397813880651983818331499886016377801938294506748620638783160802113309951152360427925892567976985195031551637749923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (490074842467364981035131297980928348782043684858166367346247397813880651983818331499886016377801938294506748620638783160802113309951152360427925892567976985195031551637749923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082P02AtanShifted.hi) = q11EdgeS002G001082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (490074842467663117733073424182956822639367499210054566538994444531175941266818817237731426355964411374355477925970432817467708898514875974543093942175661842627489142293888861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (490074842467663117733073424182956822639367499210054566538994444531175941266818817237731426355964411374355477925970432817467708898514875974543093942175661842627489142293888861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082P02AtanShifted.lo) = q11EdgeS002G001082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G001082P02AtanValue_exact : atanI q11EdgeS002G001082P02AtanArgument = q11EdgeS002G001082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G001082P02AtanArgument q11EdgeS002G001082P02AtanMagnitude q11EdgeS002G001082P02AtanPositive q11EdgeS002G001082P02AtanValue
    q11EdgeS002G001082P02AtanMagnitude_exact q11EdgeS002G001082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P02AtanArgument = N3.frac (9519263667171006765581) (716669961350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt7 : (0 : Int) * 716669961350000000000 ≤ (9519263667171006765581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9519263667171006765581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G001082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082P02AtanPositive.lo = N3.frac (490074842467364981035131297980928348782043684858166367346247397813880651983818331499886016377801938294506748620638783160802113309951152360427925892567976985195031551637749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01fa31fe02be7991
  have hBridge10 : q11EdgeS002G001082P02AtanPositive.hi = N3.frac (490074842467663117733073424182956822639367499210054566538994444531175941266818817237731426355964411374355477925970432817467708898514875974543093942175661842627489142293888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e49eae757061ccb
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1644486551014 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (490074842467364981035131297980928348782043684858166367346247397813880651983818331499886016377801938294506748620638783160802113309951152360427925892567976985195031551637749923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 194449884060396698877854370763626248223088490159917485309156448135983527377889427582972555238177028811492290464863459507662836856575956763315100693525067768901416527748661248 rfl
  have hInt13 : (490074842467364981035131297980928348782043684858166367346247397813880651983818331499886016377801938294506748620638783160802113309951152360427925892567976985195031551637749923 : Int) * 1099511627776 < ((1644486551014 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 133216515790007102310465917888816426913797378648993300118121017810439465642218495360842781003645977319311466616305303600359810523667171081323084918171469831098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G001082P02AtanPositive.lo) = N3.frac (1644486551014) 1099511627776 := root129_rdn_cert (1644486551014 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1644486551016 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (490074842467663117733073424182956822639367499210054566538994444531175941266818817237731426355964411374355477925970432817467708898514875974543093942175661842627489142293888861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 194588250264101707524282006078352270260026974933641209031939793798232533374860636778650608418610405031084362915435230477864710335870941074609610876216467647319828135344603135 rfl
  have hInt17 : (490074842467663117733073424182956822639367499210054566538994444531175941266818817237731426355964411374355477925970432817467708898514875974543093942175661842627489142293888861 : Int) * 1099511627776 ≤ (1644486551016 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 133078149586302093664038282574090404876858893875269576395337672148190459645247286165164727823212601099719394165733532630157937044372186770028574735480069952680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G001082P02AtanPositive.hi) = N3.frac (1644486551016) 1099511627776 := root129_rup_cert (1644486551016 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G001082P02AtanValue.lo = N3.frac (822243275507) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G001082P02AtanValue.hi = N3.frac (205560818877) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1644486551014 : Int) * 549755813888 = (822243275507 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G001082P02AtanPositive.lo) = q11EdgeS002G001082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1644486551016 : Int) * 137438953472 = (205560818877 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G001082P02AtanPositive.hi) = q11EdgeS002G001082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G001082P02 : EV := ⟨⟨((-255014992725 : Rat) / 549755813888), ((-255014992723 : Rat) / 549755813888)⟩, ⟨((1413522442231 : Rat) / 2199023255552), ((706761221117 : Rat) / 1099511627776)⟩, ⟨((822243275507 : Rat) / 549755813888), ((205560818877 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G001082P02AtU_exact : edge q11EdgeS002G001082P02U q11EdgeS002G001082Y = q11EdgeS002G001082P02 := by
  refine q11Edge082_exact q11EdgeS002G001082P02U q11EdgeS002G001082Y q11EdgeS002G001082P02LogArgument q11EdgeS002G001082P02AtanArgument q11EdgeS002G001082P02LogValue q11EdgeS002G001082P02AtanValue q11EdgeS002G001082P02
    q11EdgeS002G001082P02LogArgument_exact q11EdgeS002G001082P02AtanArgument_exact q11EdgeS002G001082P02LogValue_exact q11EdgeS002G001082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P02U = N3.frac (9519263667171006765581) (5019588331019675845000) := rfl
  have hBridge5 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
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
  have hInt17 : 0 < (5019588331019675845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5019588331019675844999 rfl
  have hInt18 : (0 : Int) * 5019588331019675845000 ≤ (9519263667171006765581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9519263667171006765581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G001082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003917666203935169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003917666203935168 rfl
  have hInt22 : (0 : Int) * 1003917666203935169 ≤ (143333992270000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143333992270000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G001082P02LogValue.lo = N3.frac (1413522442231) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G001082P02LogValue.hi = N3.frac (706761221117) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1413522442231 : Int) * (2199023255552 : Int) = (1413522442231 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P02LogValue.lo) = N3.frac (1413522442231) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (706761221117 : Int) * (1099511627776 : Int) = (706761221117 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P02LogValue.hi) = N3.frac (706761221117) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G001082P02AtanValue.lo = N3.frac (822243275507) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G001082P02AtanValue.hi = N3.frac (205560818877) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1413522442231 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-785500813321 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P02LogValue.lo) - (1 : Rat)) = N3.frac (-785500813321) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11038191473209717804439636541440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9519263667171006765581 : Int) * (-785500813321 : Int) * (11038191473209717804439636541440000 : Int) = (-7477389352779870861554269089104501 : Int) * 5019588331019675845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P02LogValue.lo) - (1 : Rat))) = N3.frac (-7477389352779870861554269089104501) (11038191473209717804439636541440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4311793544222546017359233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (143333992270000000 : Int) * (822243275507 : Int) * (4311793544222546017359233024 : Int) = (920745400746717330710078125 : Int) * 1003917666203935169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G001082Y * q11EdgeS002G001082P02AtanValue.lo) = N3.frac (920745400746717330710078125) (4311793544222546017359233024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11038191473209717804439636541440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4311793544222546017359233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11038191473209717804439636541440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7477389352779870861554269089104501 : Int) * 4311793544222546017359233024 + (920745400746717330710078125 : Int) * 11038191473209717804439636541440000) * (11038191473209717804439636541440000 : Int) = (-5120281126868274494936469089104501 : Int) * 11038191473209717804439636541440000 * 4311793544222546017359233024 := rfl
  have hBridge57 : ((q11EdgeS002G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P02AtanValue.lo)) = N3.frac (-5120281126868274494936469089104501) (11038191473209717804439636541440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((706761221117 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-392750406659 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P02LogValue.hi) - (1 : Rat)) = N3.frac (-392750406659) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5519095736604858902219818270720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9519263667171006765581 : Int) * (-392750406659 : Int) * (5519095736604858902219818270720000 : Int) = (-3738694676375656535276378034403879 : Int) * 5019588331019675845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P02LogValue.hi) - (1 : Rat))) = N3.frac (-3738694676375656535276378034403879) (5519095736604858902219818270720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1077948386055636504339808256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (143333992270000000 : Int) * (205560818877 : Int) * (1077948386055636504339808256 : Int) = (230186350186959281881171875 : Int) * 1003917666203935169 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G001082Y * q11EdgeS002G001082P02AtanValue.hi) = N3.frac (230186350186959281881171875) (1077948386055636504339808256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5519095736604858902219818270720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1077948386055636504339808256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5519095736604858902219818270720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3738694676375656535276378034403879 : Int) * 1077948386055636504339808256 + (230186350186959281881171875 : Int) * 5519095736604858902219818270720000) * (5519095736604858902219818270720000 : Int) = (-2560140563418425012044778034403879 : Int) * 5519095736604858902219818270720000 * 1077948386055636504339808256 := rfl
  have hBridge77 : ((q11EdgeS002G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P02AtanValue.hi)) = N3.frac (-2560140563418425012044778034403879) (5519095736604858902219818270720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11038191473209717804439636541440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-510029985450 : Int) * 11038191473209717804439636541440000 ≤ (-5120281126868274494936469089104501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1798377536972372766733641369780224 rfl
  have hInt80 : (-5120281126868274494936469089104501 : Int) * 1099511627776 < ((-510029985450 : Int)+1) * 11038191473209717804439636541440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9239813936237345037705995171659775 rfl
  have hBridge81 : (rdn ((q11EdgeS002G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P02AtanValue.lo))) = N3.frac (-510029985450) 1099511627776 := root129_rdn_cert (-510029985450 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5519095736604858902219818270720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-510029985446 : Int)-1) * 5519095736604858902219818270720000 < (-2560140563418425012044778034403879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1617687105116005802287577113296895 rfl
  have hInt84 : (-2560140563418425012044778034403879 : Int) * 1099511627776 ≤ (-510029985446 : Int) * 5519095736604858902219818270720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3901408631488853099932241157423104 rfl
  have hBridge85 : (rup ((q11EdgeS002G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P02AtanValue.hi))) = N3.frac (-510029985446) 1099511627776 := root129_rup_cert (-510029985446 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G001082P02.g.lo = N3.frac (-255014992725) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-510029985450 : Int) * 549755813888 = (-255014992725 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P02AtanValue.lo))) = q11EdgeS002G001082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G001082P02.g.hi = N3.frac (-255014992723) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-510029985446 : Int) * 549755813888 = (-255014992723 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P02AtanValue.hi))) = q11EdgeS002G001082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G001082P02.l.lo = N3.frac (1413522442231) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1413522442231 : Int) * 2199023255552 = (1413522442231 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P02LogValue.lo) = q11EdgeS002G001082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G001082P02.l.hi = N3.frac (706761221117) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (706761221117 : Int) * 1099511627776 = (706761221117 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P02LogValue.hi) = q11EdgeS002G001082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G001082P02.a.lo = N3.frac (822243275507) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (822243275507 : Int) * 549755813888 = (822243275507 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G001082P02AtanValue.lo = q11EdgeS002G001082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G001082P02.a.hi = N3.frac (205560818877) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (205560818877 : Int) * 137438953472 = (205560818877 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G001082P02AtanValue.hi = q11EdgeS002G001082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G001082P02_exact : edge (q11EdgeS002G001082X - pinnedEdge 2) q11EdgeS002G001082Y = q11EdgeS002G001082P02 := by
  rw [q11EdgeS002G001082P02U_exact]
  exact q11EdgeS002G001082P02AtU_exact

end Li2Lean.P0.Q11Data
end
