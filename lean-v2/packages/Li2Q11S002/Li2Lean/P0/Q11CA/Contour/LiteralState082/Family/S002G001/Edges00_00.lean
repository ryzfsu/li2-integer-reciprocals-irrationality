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
def q11EdgeS002G001082P00U : Rat := ((10774160749925925726831 : Rat) / 5019588331019675845000)
def q11EdgeS002G001082P00LogArgument : Rat := ((116596155698745796740703551164445515633302561 : Rat) / 25196267012908894844929516528876464025000000)
def q11EdgeS002G001082P00AtanArgument : Rat := ((10774160749925925726831 : Rat) / 716669961350000000000)
theorem q11EdgeS002G001082P00U_exact : q11EdgeS002G001082X - pinnedEdge 0 = q11EdgeS002G001082P00U := by
  have hBridge1 : q11EdgeS002G001082X = N3.frac (12029057832680844688081) (5019588331019675845000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029057832680844688081 : Int) * 32 - (8 : Int) * 5019588331019675845000) * (5019588331019675845000 : Int) = (10774160749925925726831 : Int) * 5019588331019675845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G001082X - pinnedEdge 0) = N3.frac (10774160749925925726831) (5019588331019675845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G001082P00U = N3.frac (10774160749925925726831) (5019588331019675845000) := rfl
  have hInt9 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10774160749925925726831 : Int) * 5019588331019675845000 = (10774160749925925726831 : Int) * 5019588331019675845000 := rfl
  have hBridge12 : (q11EdgeS002G001082X - pinnedEdge 0) = q11EdgeS002G001082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G001082P00LogArgument_exact : q11EdgeS002G001082P00U ^ 2 + q11EdgeS002G001082Y ^ 2 = q11EdgeS002G001082P00LogArgument := by
  have hBridge1 : q11EdgeS002G001082P00U = N3.frac (10774160749925925726831) (5019588331019675845000) := rfl
  have hInt2 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10774160749925925726831 : Int) * (10774160749925925726831 : Int) * (25196267012908894844929516528876464025000000 : Int) = (116082539865244386246881051164445515633302561 : Int) * 5019588331019675845000 * 5019588331019675845000 := rfl
  have hBridge6 : (q11EdgeS002G001082P00U * q11EdgeS002G001082P00U) = N3.frac (116082539865244386246881051164445515633302561) (25196267012908894844929516528876464025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P00U ^ 2) = (q11EdgeS002G001082P00U * q11EdgeS002G001082P00U) := pow_two q11EdgeS002G001082P00U
  have hBridge8 : (q11EdgeS002G001082P00U ^ 2) = N3.frac (116082539865244386246881051164445515633302561) (25196267012908894844929516528876464025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((116082539865244386246881051164445515633302561 : Int) * 1007850680516355793797180661155058561 + (20544633340056419752900000000000000 : Int) * 25196267012908894844929516528876464025000000) * (25196267012908894844929516528876464025000000 : Int) = (116596155698745796740703551164445515633302561 : Int) * 25196267012908894844929516528876464025000000 * 1007850680516355793797180661155058561 := rfl
  have hBridge21 : ((q11EdgeS002G001082P00U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = N3.frac (116596155698745796740703551164445515633302561) (25196267012908894844929516528876464025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G001082P00LogArgument = N3.frac (116596155698745796740703551164445515633302561) (25196267012908894844929516528876464025000000) := rfl
  have hInt23 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116596155698745796740703551164445515633302561 : Int) * 25196267012908894844929516528876464025000000 = (116596155698745796740703551164445515633302561 : Int) * 25196267012908894844929516528876464025000000 := rfl
  have hBridge26 : ((q11EdgeS002G001082P00U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = q11EdgeS002G001082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G001082P00AtanArgument_exact : q11EdgeS002G001082P00U / q11EdgeS002G001082Y = q11EdgeS002G001082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G001082P00U = N3.frac (10774160749925925726831) (5019588331019675845000) := rfl
  have hBridge2 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (143333992270000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10774160749925925726831 : Int) * 1003917666203935169 * (716669961350000000000 : Int) = (10774160749925925726831 : Int) * 5019588331019675845000 * (143333992270000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G001082P00U / q11EdgeS002G001082Y) = N3.frac (10774160749925925726831) (716669961350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G001082P00AtanArgument = N3.frac (10774160749925925726831) (716669961350000000000) := rfl
  have hInt10 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10774160749925925726831 : Int) * 716669961350000000000 = (10774160749925925726831 : Int) * 716669961350000000000 := rfl
  have hBridge13 : (q11EdgeS002G001082P00U / q11EdgeS002G001082Y) = q11EdgeS002G001082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G001082P00LogK : Int := 2
def q11EdgeS002G001082P00LogDown : Rat := ((318000551627 : Rat) / 274877906944)
def q11EdgeS002G001082P00LogUp : Rat := ((1272002206509 : Rat) / 1099511627776)
def q11EdgeS002G001082P00LogY : Rat := ((43122644683 : Rat) / 592878458571)
theorem q11EdgeS002G001082P00LogK_exact : logRed q11EdgeS002G001082P00LogArgument = q11EdgeS002G001082P00LogK := by
  have hBridge1 : q11EdgeS002G001082P00LogArgument = N3.frac (116596155698745796740703551164445515633302561) (25196267012908894844929516528876464025000000) := rfl
  have hInt2 : (25196267012908894844929516528876464025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2613427786175894162012063368262874131604959 : Int) * 116596155698745796740703551164445515633302561 + (12093681691350430141561438940789394852945783 : Int) * 25196267012908894844929516528876464025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G001082P00LogArgument.num = (116596155698745796740703551164445515633302561 : Int) ∧ q11EdgeS002G001082P00LogArgument.den = (25196267012908894844929516528876464025000000 : Nat) := N3.canonical hInt2 (-2613427786175894162012063368262874131604959) (12093681691350430141561438940789394852945783) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116596155698745796740703551164445515633302561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116596155698745796740703551164445515633302561 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116596155698745796740703551164445515633302561 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (116596155698745796740703551164445515633302561 : Int) * 1 * (100785068051635579379718066115505856100000000 : Int) = (116596155698745796740703551164445515633302561 : Int) * 25196267012908894844929516528876464025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G001082P00LogArgument / pow2z (2 : Int)) = N3.frac (116596155698745796740703551164445515633302561) (100785068051635579379718066115505856100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (116596155698745796740703551164445515633302561 : Int) * 3 ≤ (4 : Int) * 100785068051635579379718066115505856100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53351805110304927296761610968686877500092317 rfl
  have hBridge42 : (q11EdgeS002G001082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100785068051635579379718066115505856100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100785068051635579379718066115505856099999999 rfl
  have hInt45 : (2 : Int) * 100785068051635579379718066115505856100000000 ≤ (116596155698745796740703551164445515633302561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148218330992966231462674521262324834699907683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G001082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G001082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G001082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116596155698745796740703551164445515633302561 : Int) - (Nat.log2 25196267012908894844929516528876464025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G001082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G001082P00LogDown_exact : rdn (q11EdgeS002G001082P00LogArgument / pow2z q11EdgeS002G001082P00LogK) = q11EdgeS002G001082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G001082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G001082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G001082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P00LogArgument = N3.frac (116596155698745796740703551164445515633302561) (25196267012908894844929516528876464025000000) := rfl
  have hInt10 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100785068051635579379718066115505856100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116596155698745796740703551164445515633302561 : Int) * 1 * (100785068051635579379718066115505856100000000 : Int) = (116596155698745796740703551164445515633302561 : Int) * 25196267012908894844929516528876464025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P00LogArgument / pow2z q11EdgeS002G001082P00LogK) = N3.frac (116596155698745796740703551164445515633302561) (100785068051635579379718066115505856100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100785068051635579379718066115505856100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1272002206508 : Int) * 100785068051635579379718066115505856100000000 ≤ (116596155698745796740703551164445515633302561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12536206688630854409111798640622861019534336 rfl
  have hInt18 : (116596155698745796740703551164445515633302561 : Int) * 1099511627776 < ((1272002206508 : Int)+1) * 100785068051635579379718066115505856100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88248861363004724970606267474882995080465663 rfl
  have hBridge19 : (rdn (q11EdgeS002G001082P00LogArgument / pow2z q11EdgeS002G001082P00LogK)) = N3.frac (1272002206508) 1099511627776 := root129_rdn_cert (1272002206508 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G001082P00LogDown = N3.frac (318000551627) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1272002206508 : Int) * 274877906944 = (318000551627 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G001082P00LogArgument / pow2z q11EdgeS002G001082P00LogK)) = q11EdgeS002G001082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G001082P00LogUp_exact : rup (q11EdgeS002G001082P00LogArgument / pow2z q11EdgeS002G001082P00LogK) = q11EdgeS002G001082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G001082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G001082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G001082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P00LogArgument = N3.frac (116596155698745796740703551164445515633302561) (25196267012908894844929516528876464025000000) := rfl
  have hInt10 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100785068051635579379718066115505856100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116596155698745796740703551164445515633302561 : Int) * 1 * (100785068051635579379718066115505856100000000 : Int) = (116596155698745796740703551164445515633302561 : Int) * 25196267012908894844929516528876464025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P00LogArgument / pow2z q11EdgeS002G001082P00LogK) = N3.frac (116596155698745796740703551164445515633302561) (100785068051635579379718066115505856100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100785068051635579379718066115505856100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1272002206509 : Int)-1) * 100785068051635579379718066115505856100000000 < (116596155698745796740703551164445515633302561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12536206688630854409111798640622861019534335 rfl
  have hInt18 : (116596155698745796740703551164445515633302561 : Int) * 1099511627776 ≤ (1272002206509 : Int) * 100785068051635579379718066115505856100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88248861363004724970606267474882995080465664 rfl
  have hBridge19 : (rup (q11EdgeS002G001082P00LogArgument / pow2z q11EdgeS002G001082P00LogK)) = N3.frac (1272002206509) 1099511627776 := root129_rup_cert (1272002206509 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G001082P00LogUp = N3.frac (1272002206509) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1272002206509 : Int) * 1099511627776 = (1272002206509 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G001082P00LogArgument / pow2z q11EdgeS002G001082P00LogK)) = q11EdgeS002G001082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G001082P00LogY_exact : logCoordinate q11EdgeS002G001082P00LogDown = q11EdgeS002G001082P00LogY := by
  have hBridge1 : q11EdgeS002G001082P00LogDown = N3.frac (318000551627) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((318000551627 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (43122644683 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G001082P00LogDown - (1 : Rat)) = N3.frac (43122644683) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((318000551627 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (592878458571 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G001082P00LogDown + (1 : Rat)) = N3.frac (592878458571) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43122644683 : Int) * 274877906944 * (592878458571 : Int) = (43122644683 : Int) * 274877906944 * (592878458571 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G001082P00LogDown - (1 : Rat)) / (q11EdgeS002G001082P00LogDown + (1 : Rat))) = N3.frac (43122644683) (592878458571) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G001082P00LogDown = ((q11EdgeS002G001082P00LogDown - (1 : Rat)) / (q11EdgeS002G001082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G001082P00LogDown = N3.frac (43122644683) (592878458571) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G001082P00LogY = N3.frac (43122644683) (592878458571) := rfl
  have hInt23 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43122644683 : Int) * 592878458571 = (43122644683 : Int) * 592878458571 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G001082P00LogDown = q11EdgeS002G001082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G001082P00LogH0 : Rat := ((32850690352648960837338259356399049890129741568701955945866557007944642034542615966517307756949652574248862379292095444 : Rat) / 32792678514403086284211562937835343086463203861409246565265931665479267429814969013652506532182478851499466167322737895)
def q11EdgeS002G001082P00LogH1 : Rat := ((31196498494019189856471334952698842019872824715102807745941169314097073109847969120472541307541 : Rat) / 93292246073563461065146404213382787546550290994095637172417588827572420901929738069703355984095)
def q11EdgeS002G001082P00LogH2 : Rat := ((53283036731984038600375602569912481978165559830634819819460009589965984 : Rat) / 265408120706810239820546469461829546701769741561167690155558688396102295)
def q11EdgeS002G001082P00LogH3 : Rat := ((21662363303794356597791760307720434022974133945 : Rat) / 151012487107611812274651083802291212587826282499)
def q11EdgeS002G001082P00LogH4 : Rat := ((47941846856455321117492 : Rat) / 429617059223641621886939)
def q11EdgeS002G001082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082P00LogP1 : Rat := ((1859562484456268170489 : Rat) / 351504866637524963362041)
def q11EdgeS002G001082P00LogP2 : Rat := ((3457972633597168601177501312753379170499121 : Rat) / 123555671269864210042896341292783719390039685681)
def q11EdgeS002G001082P00LogP3 : Rat := ((6430316181713735546504848918726668464805585083952718339652640169 : Rat) / 43430419752023493788816695002844834914835048619100167480000512646634921)
def q11EdgeS002G001082P00LogP4 : Rat := ((11957574734706938049673992567877811721973107247679360045561153519235447629668261772641 : Rat) / 15266003902946748174296684325826274325799138526306558810031969080875487056679411684133276433761)
def q11EdgeS002G001082P00LogP5 : Rat := ((22235857381743135479376109165220216566026420998374502367011299611009321976667846517920250597235645143791449 : Rat) / 5366074665993232301052801208009419777784887904594240347043516090714789215787904020415864705266223812063549009198266201)
def q11EdgeS002G001082P00LogP6 : Rat := ((41348966196809515228799434424441475644488214682744294765228238998578774222393711414813111189660921710136481490974657772192348561 : Rat) / 1886201359836952431723748366675936992416044649362136466663933828764773952120604534463595316434977445678642292657491299295944732295825056676241)
theorem q11EdgeS002G001082P00LogH6_exact : hsum (q11EdgeS002G001082P00LogY ^ 2) 6 0 = q11EdgeS002G001082P00LogH6 := by
  have hBridge1 : q11EdgeS002G001082P00LogY = N3.frac (43122644683) (592878458571) := rfl
  have hInt2 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43122644683 : Int) * (43122644683 : Int) * (351504866637524963362041 : Int) = (1859562484456268170489 : Int) * 592878458571 * 592878458571 := rfl
  have hBridge6 : (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogY) = N3.frac (1859562484456268170489) (351504866637524963362041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P00LogY ^ 2) = (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogY) := pow_two q11EdgeS002G001082P00LogY
  have hBridge8 : (q11EdgeS002G001082P00LogY ^ 2) = N3.frac (1859562484456268170489) (351504866637524963362041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G001082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G001082P00LogH5_exact : hsum (q11EdgeS002G001082P00LogY ^ 2) 5 1 = q11EdgeS002G001082P00LogH5 := by
  have hBridge1 : q11EdgeS002G001082P00LogY = N3.frac (43122644683) (592878458571) := rfl
  have hInt2 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43122644683 : Int) * (43122644683 : Int) * (351504866637524963362041 : Int) = (1859562484456268170489 : Int) * 592878458571 * 592878458571 := rfl
  have hBridge6 : (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogY) = N3.frac (1859562484456268170489) (351504866637524963362041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P00LogY ^ 2) = (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogY) := pow_two q11EdgeS002G001082P00LogY
  have hBridge8 : (q11EdgeS002G001082P00LogY ^ 2) = N3.frac (1859562484456268170489) (351504866637524963362041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1859562484456268170489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 351504866637524963362041 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G001082P00LogY ^ 2) * q11EdgeS002G001082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082P00LogY ^ 2) * q11EdgeS002G001082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082P00LogY ^ 2) * q11EdgeS002G001082P00LogH6)) = q11EdgeS002G001082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P00LogY ^ 2) 5 0 q11EdgeS002G001082P00LogH6 q11EdgeS002G001082P00LogH5 q11EdgeS002G001082P00LogH6_exact hBridge32
theorem q11EdgeS002G001082P00LogH4_exact : hsum (q11EdgeS002G001082P00LogY ^ 2) 4 2 = q11EdgeS002G001082P00LogH4 := by
  have hBridge1 : q11EdgeS002G001082P00LogY = N3.frac (43122644683) (592878458571) := rfl
  have hInt2 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43122644683 : Int) * (43122644683 : Int) * (351504866637524963362041 : Int) = (1859562484456268170489 : Int) * 592878458571 * 592878458571 := rfl
  have hBridge6 : (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogY) = N3.frac (1859562484456268170489) (351504866637524963362041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P00LogY ^ 2) = (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogY) := pow_two q11EdgeS002G001082P00LogY
  have hBridge8 : (q11EdgeS002G001082P00LogY ^ 2) = N3.frac (1859562484456268170489) (351504866637524963362041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P00LogH4 = N3.frac (47941846856455321117492) (429617059223641621886939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3866553533012774596982451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1859562484456268170489 : Int) * (1 : Int) * (3866553533012774596982451 : Int) = (1859562484456268170489 : Int) * 351504866637524963362041 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G001082P00LogY ^ 2) * q11EdgeS002G001082P00LogH5) = N3.frac (1859562484456268170489) (3866553533012774596982451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3866553533012774596982451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (429617059223641621886939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3866553533012774596982451 + (1859562484456268170489 : Int) * 9) * (429617059223641621886939 : Int) = (47941846856455321117492 : Int) * 9 * 3866553533012774596982451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082P00LogY ^ 2) * q11EdgeS002G001082P00LogH5)) = N3.frac (47941846856455321117492) (429617059223641621886939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (429617059223641621886939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (429617059223641621886939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47941846856455321117492 : Int) * 429617059223641621886939 = (47941846856455321117492 : Int) * 429617059223641621886939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082P00LogY ^ 2) * q11EdgeS002G001082P00LogH5)) = q11EdgeS002G001082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P00LogY ^ 2) 4 1 q11EdgeS002G001082P00LogH5 q11EdgeS002G001082P00LogH4 q11EdgeS002G001082P00LogH5_exact hBridge32
theorem q11EdgeS002G001082P00LogH3_exact : hsum (q11EdgeS002G001082P00LogY ^ 2) 3 3 = q11EdgeS002G001082P00LogH3 := by
  have hBridge1 : q11EdgeS002G001082P00LogY = N3.frac (43122644683) (592878458571) := rfl
  have hInt2 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43122644683 : Int) * (43122644683 : Int) * (351504866637524963362041 : Int) = (1859562484456268170489 : Int) * 592878458571 * 592878458571 := rfl
  have hBridge6 : (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogY) = N3.frac (1859562484456268170489) (351504866637524963362041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P00LogY ^ 2) = (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogY) := pow_two q11EdgeS002G001082P00LogY
  have hBridge8 : (q11EdgeS002G001082P00LogY ^ 2) = N3.frac (1859562484456268170489) (351504866637524963362041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P00LogH3 = N3.frac (21662363303794356597791760307720434022974133945) (151012487107611812274651083802291212587826282499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P00LogH4 = N3.frac (47941846856455321117492) (429617059223641621886939) := rfl
  have hInt19 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (429617059223641621886939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (151012487107611812274651083802291212587826282499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1859562484456268170489 : Int) * (47941846856455321117492 : Int) * (151012487107611812274651083802291212587826282499 : Int) = (89150859849811987127319764535975081856093588 : Int) * 351504866637524963362041 * 429617059223641621886939 := rfl
  have hBridge23 : ((q11EdgeS002G001082P00LogY ^ 2) * q11EdgeS002G001082P00LogH4) = N3.frac (89150859849811987127319764535975081856093588) (151012487107611812274651083802291212587826282499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (151012487107611812274651083802291212587826282499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (151012487107611812274651083802291212587826282499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 151012487107611812274651083802291212587826282499 + (89150859849811987127319764535975081856093588 : Int) * 7) * (151012487107611812274651083802291212587826282499 : Int) = (21662363303794356597791760307720434022974133945 : Int) * 7 * 151012487107611812274651083802291212587826282499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082P00LogY ^ 2) * q11EdgeS002G001082P00LogH4)) = N3.frac (21662363303794356597791760307720434022974133945) (151012487107611812274651083802291212587826282499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (151012487107611812274651083802291212587826282499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (151012487107611812274651083802291212587826282499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21662363303794356597791760307720434022974133945 : Int) * 151012487107611812274651083802291212587826282499 = (21662363303794356597791760307720434022974133945 : Int) * 151012487107611812274651083802291212587826282499 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082P00LogY ^ 2) * q11EdgeS002G001082P00LogH4)) = q11EdgeS002G001082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P00LogY ^ 2) 3 2 q11EdgeS002G001082P00LogH4 q11EdgeS002G001082P00LogH3 q11EdgeS002G001082P00LogH4_exact hBridge32
theorem q11EdgeS002G001082P00LogH2_exact : hsum (q11EdgeS002G001082P00LogY ^ 2) 2 4 = q11EdgeS002G001082P00LogH2 := by
  have hBridge1 : q11EdgeS002G001082P00LogY = N3.frac (43122644683) (592878458571) := rfl
  have hInt2 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43122644683 : Int) * (43122644683 : Int) * (351504866637524963362041 : Int) = (1859562484456268170489 : Int) * 592878458571 * 592878458571 := rfl
  have hBridge6 : (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogY) = N3.frac (1859562484456268170489) (351504866637524963362041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P00LogY ^ 2) = (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogY) := pow_two q11EdgeS002G001082P00LogY
  have hBridge8 : (q11EdgeS002G001082P00LogY ^ 2) = N3.frac (1859562484456268170489) (351504866637524963362041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P00LogH2 = N3.frac (53283036731984038600375602569912481978165559830634819819460009589965984) (265408120706810239820546469461829546701769741561167690155558688396102295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P00LogH3 = N3.frac (21662363303794356597791760307720434022974133945) (151012487107611812274651083802291212587826282499) := rfl
  have hInt19 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (151012487107611812274651083802291212587826282499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53081624141362047964109293892365909340353948312233538031111737679220459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1859562484456268170489 : Int) * (21662363303794356597791760307720434022974133945 : Int) * (53081624141362047964109293892365909340353948312233538031111737679220459 : Int) = (40282518124398127253261735509314527562322303680256357669654382149105 : Int) * 351504866637524963362041 * 151012487107611812274651083802291212587826282499 := rfl
  have hBridge23 : ((q11EdgeS002G001082P00LogY ^ 2) * q11EdgeS002G001082P00LogH3) = N3.frac (40282518124398127253261735509314527562322303680256357669654382149105) (53081624141362047964109293892365909340353948312233538031111737679220459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53081624141362047964109293892365909340353948312233538031111737679220459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (265408120706810239820546469461829546701769741561167690155558688396102295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53081624141362047964109293892365909340353948312233538031111737679220459 + (40282518124398127253261735509314527562322303680256357669654382149105 : Int) * 5) * (265408120706810239820546469461829546701769741561167690155558688396102295 : Int) = (53283036731984038600375602569912481978165559830634819819460009589965984 : Int) * 5 * 53081624141362047964109293892365909340353948312233538031111737679220459 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082P00LogY ^ 2) * q11EdgeS002G001082P00LogH3)) = N3.frac (53283036731984038600375602569912481978165559830634819819460009589965984) (265408120706810239820546469461829546701769741561167690155558688396102295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (265408120706810239820546469461829546701769741561167690155558688396102295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (265408120706810239820546469461829546701769741561167690155558688396102295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53283036731984038600375602569912481978165559830634819819460009589965984 : Int) * 265408120706810239820546469461829546701769741561167690155558688396102295 = (53283036731984038600375602569912481978165559830634819819460009589965984 : Int) * 265408120706810239820546469461829546701769741561167690155558688396102295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082P00LogY ^ 2) * q11EdgeS002G001082P00LogH3)) = q11EdgeS002G001082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P00LogY ^ 2) 2 3 q11EdgeS002G001082P00LogH3 q11EdgeS002G001082P00LogH2 q11EdgeS002G001082P00LogH3_exact hBridge32
theorem q11EdgeS002G001082P00LogH1_exact : hsum (q11EdgeS002G001082P00LogY ^ 2) 1 5 = q11EdgeS002G001082P00LogH1 := by
  have hBridge1 : q11EdgeS002G001082P00LogY = N3.frac (43122644683) (592878458571) := rfl
  have hInt2 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43122644683 : Int) * (43122644683 : Int) * (351504866637524963362041 : Int) = (1859562484456268170489 : Int) * 592878458571 * 592878458571 := rfl
  have hBridge6 : (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogY) = N3.frac (1859562484456268170489) (351504866637524963362041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P00LogY ^ 2) = (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogY) := pow_two q11EdgeS002G001082P00LogY
  have hBridge8 : (q11EdgeS002G001082P00LogY ^ 2) = N3.frac (1859562484456268170489) (351504866637524963362041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P00LogH1 = N3.frac (31196498494019189856471334952698842019872824715102807745941169314097073109847969120472541307541) (93292246073563461065146404213382787546550290994095637172417588827572420901929738069703355984095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P00LogH2 = N3.frac (53283036731984038600375602569912481978165559830634819819460009589965984) (265408120706810239820546469461829546701769741561167690155558688396102295) := rfl
  have hInt19 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (265408120706810239820546469461829546701769741561167690155558688396102295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93292246073563461065146404213382787546550290994095637172417588827572420901929738069703355984095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1859562484456268170489 : Int) * (53283036731984038600375602569912481978165559830634819819460009589965984 : Int) * (93292246073563461065146404213382787546550290994095637172417588827572420901929738069703355984095 : Int) = (99083136164702834755866881571246171022727717070928688468639704906266142538056430571422646176 : Int) * 351504866637524963362041 * 265408120706810239820546469461829546701769741561167690155558688396102295 := rfl
  have hBridge23 : ((q11EdgeS002G001082P00LogY ^ 2) * q11EdgeS002G001082P00LogH2) = N3.frac (99083136164702834755866881571246171022727717070928688468639704906266142538056430571422646176) (93292246073563461065146404213382787546550290994095637172417588827572420901929738069703355984095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93292246073563461065146404213382787546550290994095637172417588827572420901929738069703355984095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (93292246073563461065146404213382787546550290994095637172417588827572420901929738069703355984095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 93292246073563461065146404213382787546550290994095637172417588827572420901929738069703355984095 + (99083136164702834755866881571246171022727717070928688468639704906266142538056430571422646176 : Int) * 3) * (93292246073563461065146404213382787546550290994095637172417588827572420901929738069703355984095 : Int) = (31196498494019189856471334952698842019872824715102807745941169314097073109847969120472541307541 : Int) * 3 * 93292246073563461065146404213382787546550290994095637172417588827572420901929738069703355984095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082P00LogY ^ 2) * q11EdgeS002G001082P00LogH2)) = N3.frac (31196498494019189856471334952698842019872824715102807745941169314097073109847969120472541307541) (93292246073563461065146404213382787546550290994095637172417588827572420901929738069703355984095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93292246073563461065146404213382787546550290994095637172417588827572420901929738069703355984095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93292246073563461065146404213382787546550290994095637172417588827572420901929738069703355984095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31196498494019189856471334952698842019872824715102807745941169314097073109847969120472541307541 : Int) * 93292246073563461065146404213382787546550290994095637172417588827572420901929738069703355984095 = (31196498494019189856471334952698842019872824715102807745941169314097073109847969120472541307541 : Int) * 93292246073563461065146404213382787546550290994095637172417588827572420901929738069703355984095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082P00LogY ^ 2) * q11EdgeS002G001082P00LogH2)) = q11EdgeS002G001082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P00LogY ^ 2) 1 4 q11EdgeS002G001082P00LogH2 q11EdgeS002G001082P00LogH1 q11EdgeS002G001082P00LogH2_exact hBridge32
theorem q11EdgeS002G001082P00LogH0_exact : hsum (q11EdgeS002G001082P00LogY ^ 2) 0 6 = q11EdgeS002G001082P00LogH0 := by
  have hBridge1 : q11EdgeS002G001082P00LogY = N3.frac (43122644683) (592878458571) := rfl
  have hInt2 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43122644683 : Int) * (43122644683 : Int) * (351504866637524963362041 : Int) = (1859562484456268170489 : Int) * 592878458571 * 592878458571 := rfl
  have hBridge6 : (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogY) = N3.frac (1859562484456268170489) (351504866637524963362041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P00LogY ^ 2) = (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogY) := pow_two q11EdgeS002G001082P00LogY
  have hBridge8 : (q11EdgeS002G001082P00LogY ^ 2) = N3.frac (1859562484456268170489) (351504866637524963362041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P00LogH0 = N3.frac (32850690352648960837338259356399049890129741568701955945866557007944642034542615966517307756949652574248862379292095444) (32792678514403086284211562937835343086463203861409246565265931665479267429814969013652506532182478851499466167322737895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P00LogH1 = N3.frac (31196498494019189856471334952698842019872824715102807745941169314097073109847969120472541307541) (93292246073563461065146404213382787546550290994095637172417588827572420901929738069703355984095) := rfl
  have hInt19 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93292246073563461065146404213382787546550290994095637172417588827572420901929738069703355984095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32792678514403086284211562937835343086463203861409246565265931665479267429814969013652506532182478851499466167322737895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1859562484456268170489 : Int) * (31196498494019189856471334952698842019872824715102807745941169314097073109847969120472541307541 : Int) * (32792678514403086284211562937835343086463203861409246565265931665479267429814969013652506532182478851499466167322737895 : Int) = (58011838245874553126696418563706803666537707292709380600625342465374604727646952864801224767173722749396211969357549 : Int) * 351504866637524963362041 * 93292246073563461065146404213382787546550290994095637172417588827572420901929738069703355984095 := rfl
  have hBridge23 : ((q11EdgeS002G001082P00LogY ^ 2) * q11EdgeS002G001082P00LogH1) = N3.frac (58011838245874553126696418563706803666537707292709380600625342465374604727646952864801224767173722749396211969357549) (32792678514403086284211562937835343086463203861409246565265931665479267429814969013652506532182478851499466167322737895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32792678514403086284211562937835343086463203861409246565265931665479267429814969013652506532182478851499466167322737895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32792678514403086284211562937835343086463203861409246565265931665479267429814969013652506532182478851499466167322737895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32792678514403086284211562937835343086463203861409246565265931665479267429814969013652506532182478851499466167322737895 + (58011838245874553126696418563706803666537707292709380600625342465374604727646952864801224767173722749396211969357549 : Int) * 1) * (32792678514403086284211562937835343086463203861409246565265931665479267429814969013652506532182478851499466167322737895 : Int) = (32850690352648960837338259356399049890129741568701955945866557007944642034542615966517307756949652574248862379292095444 : Int) * 1 * 32792678514403086284211562937835343086463203861409246565265931665479267429814969013652506532182478851499466167322737895 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082P00LogY ^ 2) * q11EdgeS002G001082P00LogH1)) = N3.frac (32850690352648960837338259356399049890129741568701955945866557007944642034542615966517307756949652574248862379292095444) (32792678514403086284211562937835343086463203861409246565265931665479267429814969013652506532182478851499466167322737895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32792678514403086284211562937835343086463203861409246565265931665479267429814969013652506532182478851499466167322737895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32792678514403086284211562937835343086463203861409246565265931665479267429814969013652506532182478851499466167322737895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32850690352648960837338259356399049890129741568701955945866557007944642034542615966517307756949652574248862379292095444 : Int) * 32792678514403086284211562937835343086463203861409246565265931665479267429814969013652506532182478851499466167322737895 = (32850690352648960837338259356399049890129741568701955945866557007944642034542615966517307756949652574248862379292095444 : Int) * 32792678514403086284211562937835343086463203861409246565265931665479267429814969013652506532182478851499466167322737895 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082P00LogY ^ 2) * q11EdgeS002G001082P00LogH1)) = q11EdgeS002G001082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P00LogY ^ 2) 0 5 q11EdgeS002G001082P00LogH1 q11EdgeS002G001082P00LogH0 q11EdgeS002G001082P00LogH1_exact hBridge32
theorem q11EdgeS002G001082P00LogP0_exact : (q11EdgeS002G001082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G001082P00LogP0 := by
  have hBridge1 : q11EdgeS002G001082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G001082P00LogP1_exact : (q11EdgeS002G001082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G001082P00LogP1 := by
  have hBridge1 : q11EdgeS002G001082P00LogP1 = N3.frac (1859562484456268170489) (351504866637524963362041) := rfl
  have hBridge2 : q11EdgeS002G001082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082P00LogY = N3.frac (43122644683) (592878458571) := rfl
  have hInt4 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43122644683 : Int) * (43122644683 : Int) * (351504866637524963362041 : Int) = (1859562484456268170489 : Int) * 592878458571 * 592878458571 := rfl
  have hBridge8 : (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogY) = N3.frac (1859562484456268170489) (351504866637524963362041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P00LogY ^ 2) = (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogY) := pow_two q11EdgeS002G001082P00LogY
  have hBridge10 : (q11EdgeS002G001082P00LogY ^ 2) = N3.frac (1859562484456268170489) (351504866637524963362041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1859562484456268170489 : Int) * (351504866637524963362041 : Int) = (1859562484456268170489 : Int) * 1 * 351504866637524963362041 := rfl
  have hBridge15 : (q11EdgeS002G001082P00LogP0 * (q11EdgeS002G001082P00LogY ^ 2)) = N3.frac (1859562484456268170489) (351504866637524963362041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1859562484456268170489 : Int) * 351504866637524963362041 = (1859562484456268170489 : Int) * 351504866637524963362041 := rfl
  have hBridge19 : (q11EdgeS002G001082P00LogP0 * (q11EdgeS002G001082P00LogY ^ 2)) = q11EdgeS002G001082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P00LogY ^ 2) 0 q11EdgeS002G001082P00LogP0 q11EdgeS002G001082P00LogP1 q11EdgeS002G001082P00LogP0_exact hBridge19
theorem q11EdgeS002G001082P00LogP2_exact : (q11EdgeS002G001082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G001082P00LogP2 := by
  have hBridge1 : q11EdgeS002G001082P00LogP2 = N3.frac (3457972633597168601177501312753379170499121) (123555671269864210042896341292783719390039685681) := rfl
  have hBridge2 : q11EdgeS002G001082P00LogP1 = N3.frac (1859562484456268170489) (351504866637524963362041) := rfl
  have hBridge3 : q11EdgeS002G001082P00LogY = N3.frac (43122644683) (592878458571) := rfl
  have hInt4 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43122644683 : Int) * (43122644683 : Int) * (351504866637524963362041 : Int) = (1859562484456268170489 : Int) * 592878458571 * 592878458571 := rfl
  have hBridge8 : (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogY) = N3.frac (1859562484456268170489) (351504866637524963362041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P00LogY ^ 2) = (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogY) := pow_two q11EdgeS002G001082P00LogY
  have hBridge10 : (q11EdgeS002G001082P00LogY ^ 2) = N3.frac (1859562484456268170489) (351504866637524963362041) := hBridge9.trans hBridge8
  have hInt11 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123555671269864210042896341292783719390039685681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1859562484456268170489 : Int) * (1859562484456268170489 : Int) * (123555671269864210042896341292783719390039685681 : Int) = (3457972633597168601177501312753379170499121 : Int) * 351504866637524963362041 * 351504866637524963362041 := rfl
  have hBridge15 : (q11EdgeS002G001082P00LogP1 * (q11EdgeS002G001082P00LogY ^ 2)) = N3.frac (3457972633597168601177501312753379170499121) (123555671269864210042896341292783719390039685681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (123555671269864210042896341292783719390039685681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (123555671269864210042896341292783719390039685681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3457972633597168601177501312753379170499121 : Int) * 123555671269864210042896341292783719390039685681 = (3457972633597168601177501312753379170499121 : Int) * 123555671269864210042896341292783719390039685681 := rfl
  have hBridge19 : (q11EdgeS002G001082P00LogP1 * (q11EdgeS002G001082P00LogY ^ 2)) = q11EdgeS002G001082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P00LogY ^ 2) 1 q11EdgeS002G001082P00LogP1 q11EdgeS002G001082P00LogP2 q11EdgeS002G001082P00LogP1_exact hBridge19
theorem q11EdgeS002G001082P00LogP3_exact : (q11EdgeS002G001082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G001082P00LogP3 := by
  have hBridge1 : q11EdgeS002G001082P00LogP3 = N3.frac (6430316181713735546504848918726668464805585083952718339652640169) (43430419752023493788816695002844834914835048619100167480000512646634921) := rfl
  have hBridge2 : q11EdgeS002G001082P00LogP2 = N3.frac (3457972633597168601177501312753379170499121) (123555671269864210042896341292783719390039685681) := rfl
  have hBridge3 : q11EdgeS002G001082P00LogY = N3.frac (43122644683) (592878458571) := rfl
  have hInt4 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43122644683 : Int) * (43122644683 : Int) * (351504866637524963362041 : Int) = (1859562484456268170489 : Int) * 592878458571 * 592878458571 := rfl
  have hBridge8 : (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogY) = N3.frac (1859562484456268170489) (351504866637524963362041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P00LogY ^ 2) = (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogY) := pow_two q11EdgeS002G001082P00LogY
  have hBridge10 : (q11EdgeS002G001082P00LogY ^ 2) = N3.frac (1859562484456268170489) (351504866637524963362041) := hBridge9.trans hBridge8
  have hInt11 : (123555671269864210042896341292783719390039685681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43430419752023493788816695002844834914835048619100167480000512646634921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3457972633597168601177501312753379170499121 : Int) * (1859562484456268170489 : Int) * (43430419752023493788816695002844834914835048619100167480000512646634921 : Int) = (6430316181713735546504848918726668464805585083952718339652640169 : Int) * 123555671269864210042896341292783719390039685681 * 351504866637524963362041 := rfl
  have hBridge15 : (q11EdgeS002G001082P00LogP2 * (q11EdgeS002G001082P00LogY ^ 2)) = N3.frac (6430316181713735546504848918726668464805585083952718339652640169) (43430419752023493788816695002844834914835048619100167480000512646634921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43430419752023493788816695002844834914835048619100167480000512646634921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43430419752023493788816695002844834914835048619100167480000512646634921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6430316181713735546504848918726668464805585083952718339652640169 : Int) * 43430419752023493788816695002844834914835048619100167480000512646634921 = (6430316181713735546504848918726668464805585083952718339652640169 : Int) * 43430419752023493788816695002844834914835048619100167480000512646634921 := rfl
  have hBridge19 : (q11EdgeS002G001082P00LogP2 * (q11EdgeS002G001082P00LogY ^ 2)) = q11EdgeS002G001082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P00LogY ^ 2) 2 q11EdgeS002G001082P00LogP2 q11EdgeS002G001082P00LogP3 q11EdgeS002G001082P00LogP2_exact hBridge19
theorem q11EdgeS002G001082P00LogP4_exact : (q11EdgeS002G001082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G001082P00LogP4 := by
  have hBridge1 : q11EdgeS002G001082P00LogP4 = N3.frac (11957574734706938049673992567877811721973107247679360045561153519235447629668261772641) (15266003902946748174296684325826274325799138526306558810031969080875487056679411684133276433761) := rfl
  have hBridge2 : q11EdgeS002G001082P00LogP3 = N3.frac (6430316181713735546504848918726668464805585083952718339652640169) (43430419752023493788816695002844834914835048619100167480000512646634921) := rfl
  have hBridge3 : q11EdgeS002G001082P00LogY = N3.frac (43122644683) (592878458571) := rfl
  have hInt4 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43122644683 : Int) * (43122644683 : Int) * (351504866637524963362041 : Int) = (1859562484456268170489 : Int) * 592878458571 * 592878458571 := rfl
  have hBridge8 : (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogY) = N3.frac (1859562484456268170489) (351504866637524963362041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P00LogY ^ 2) = (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogY) := pow_two q11EdgeS002G001082P00LogY
  have hBridge10 : (q11EdgeS002G001082P00LogY ^ 2) = N3.frac (1859562484456268170489) (351504866637524963362041) := hBridge9.trans hBridge8
  have hInt11 : (43430419752023493788816695002844834914835048619100167480000512646634921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15266003902946748174296684325826274325799138526306558810031969080875487056679411684133276433761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6430316181713735546504848918726668464805585083952718339652640169 : Int) * (1859562484456268170489 : Int) * (15266003902946748174296684325826274325799138526306558810031969080875487056679411684133276433761 : Int) = (11957574734706938049673992567877811721973107247679360045561153519235447629668261772641 : Int) * 43430419752023493788816695002844834914835048619100167480000512646634921 * 351504866637524963362041 := rfl
  have hBridge15 : (q11EdgeS002G001082P00LogP3 * (q11EdgeS002G001082P00LogY ^ 2)) = N3.frac (11957574734706938049673992567877811721973107247679360045561153519235447629668261772641) (15266003902946748174296684325826274325799138526306558810031969080875487056679411684133276433761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15266003902946748174296684325826274325799138526306558810031969080875487056679411684133276433761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15266003902946748174296684325826274325799138526306558810031969080875487056679411684133276433761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11957574734706938049673992567877811721973107247679360045561153519235447629668261772641 : Int) * 15266003902946748174296684325826274325799138526306558810031969080875487056679411684133276433761 = (11957574734706938049673992567877811721973107247679360045561153519235447629668261772641 : Int) * 15266003902946748174296684325826274325799138526306558810031969080875487056679411684133276433761 := rfl
  have hBridge19 : (q11EdgeS002G001082P00LogP3 * (q11EdgeS002G001082P00LogY ^ 2)) = q11EdgeS002G001082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P00LogY ^ 2) 3 q11EdgeS002G001082P00LogP3 q11EdgeS002G001082P00LogP4 q11EdgeS002G001082P00LogP3_exact hBridge19
theorem q11EdgeS002G001082P00LogP5_exact : (q11EdgeS002G001082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G001082P00LogP5 := by
  have hBridge1 : q11EdgeS002G001082P00LogP5 = N3.frac (22235857381743135479376109165220216566026420998374502367011299611009321976667846517920250597235645143791449) (5366074665993232301052801208009419777784887904594240347043516090714789215787904020415864705266223812063549009198266201) := rfl
  have hBridge2 : q11EdgeS002G001082P00LogP4 = N3.frac (11957574734706938049673992567877811721973107247679360045561153519235447629668261772641) (15266003902946748174296684325826274325799138526306558810031969080875487056679411684133276433761) := rfl
  have hBridge3 : q11EdgeS002G001082P00LogY = N3.frac (43122644683) (592878458571) := rfl
  have hInt4 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43122644683 : Int) * (43122644683 : Int) * (351504866637524963362041 : Int) = (1859562484456268170489 : Int) * 592878458571 * 592878458571 := rfl
  have hBridge8 : (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogY) = N3.frac (1859562484456268170489) (351504866637524963362041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P00LogY ^ 2) = (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogY) := pow_two q11EdgeS002G001082P00LogY
  have hBridge10 : (q11EdgeS002G001082P00LogY ^ 2) = N3.frac (1859562484456268170489) (351504866637524963362041) := hBridge9.trans hBridge8
  have hInt11 : (15266003902946748174296684325826274325799138526306558810031969080875487056679411684133276433761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5366074665993232301052801208009419777784887904594240347043516090714789215787904020415864705266223812063549009198266201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11957574734706938049673992567877811721973107247679360045561153519235447629668261772641 : Int) * (1859562484456268170489 : Int) * (5366074665993232301052801208009419777784887904594240347043516090714789215787904020415864705266223812063549009198266201 : Int) = (22235857381743135479376109165220216566026420998374502367011299611009321976667846517920250597235645143791449 : Int) * 15266003902946748174296684325826274325799138526306558810031969080875487056679411684133276433761 * 351504866637524963362041 := rfl
  have hBridge15 : (q11EdgeS002G001082P00LogP4 * (q11EdgeS002G001082P00LogY ^ 2)) = N3.frac (22235857381743135479376109165220216566026420998374502367011299611009321976667846517920250597235645143791449) (5366074665993232301052801208009419777784887904594240347043516090714789215787904020415864705266223812063549009198266201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5366074665993232301052801208009419777784887904594240347043516090714789215787904020415864705266223812063549009198266201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5366074665993232301052801208009419777784887904594240347043516090714789215787904020415864705266223812063549009198266201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22235857381743135479376109165220216566026420998374502367011299611009321976667846517920250597235645143791449 : Int) * 5366074665993232301052801208009419777784887904594240347043516090714789215787904020415864705266223812063549009198266201 = (22235857381743135479376109165220216566026420998374502367011299611009321976667846517920250597235645143791449 : Int) * 5366074665993232301052801208009419777784887904594240347043516090714789215787904020415864705266223812063549009198266201 := rfl
  have hBridge19 : (q11EdgeS002G001082P00LogP4 * (q11EdgeS002G001082P00LogY ^ 2)) = q11EdgeS002G001082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P00LogY ^ 2) 4 q11EdgeS002G001082P00LogP4 q11EdgeS002G001082P00LogP5 q11EdgeS002G001082P00LogP4_exact hBridge19
theorem q11EdgeS002G001082P00LogP6_exact : (q11EdgeS002G001082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G001082P00LogP6 := by
  have hBridge1 : q11EdgeS002G001082P00LogP6 = N3.frac (41348966196809515228799434424441475644488214682744294765228238998578774222393711414813111189660921710136481490974657772192348561) (1886201359836952431723748366675936992416044649362136466663933828764773952120604534463595316434977445678642292657491299295944732295825056676241) := rfl
  have hBridge2 : q11EdgeS002G001082P00LogP5 = N3.frac (22235857381743135479376109165220216566026420998374502367011299611009321976667846517920250597235645143791449) (5366074665993232301052801208009419777784887904594240347043516090714789215787904020415864705266223812063549009198266201) := rfl
  have hBridge3 : q11EdgeS002G001082P00LogY = N3.frac (43122644683) (592878458571) := rfl
  have hInt4 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43122644683 : Int) * (43122644683 : Int) * (351504866637524963362041 : Int) = (1859562484456268170489 : Int) * 592878458571 * 592878458571 := rfl
  have hBridge8 : (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogY) = N3.frac (1859562484456268170489) (351504866637524963362041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P00LogY ^ 2) = (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogY) := pow_two q11EdgeS002G001082P00LogY
  have hBridge10 : (q11EdgeS002G001082P00LogY ^ 2) = N3.frac (1859562484456268170489) (351504866637524963362041) := hBridge9.trans hBridge8
  have hInt11 : (5366074665993232301052801208009419777784887904594240347043516090714789215787904020415864705266223812063549009198266201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1886201359836952431723748366675936992416044649362136466663933828764773952120604534463595316434977445678642292657491299295944732295825056676241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22235857381743135479376109165220216566026420998374502367011299611009321976667846517920250597235645143791449 : Int) * (1859562484456268170489 : Int) * (1886201359836952431723748366675936992416044649362136466663933828764773952120604534463595316434977445678642292657491299295944732295825056676241 : Int) = (41348966196809515228799434424441475644488214682744294765228238998578774222393711414813111189660921710136481490974657772192348561 : Int) * 5366074665993232301052801208009419777784887904594240347043516090714789215787904020415864705266223812063549009198266201 * 351504866637524963362041 := rfl
  have hBridge15 : (q11EdgeS002G001082P00LogP5 * (q11EdgeS002G001082P00LogY ^ 2)) = N3.frac (41348966196809515228799434424441475644488214682744294765228238998578774222393711414813111189660921710136481490974657772192348561) (1886201359836952431723748366675936992416044649362136466663933828764773952120604534463595316434977445678642292657491299295944732295825056676241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1886201359836952431723748366675936992416044649362136466663933828764773952120604534463595316434977445678642292657491299295944732295825056676241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1886201359836952431723748366675936992416044649362136466663933828764773952120604534463595316434977445678642292657491299295944732295825056676241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41348966196809515228799434424441475644488214682744294765228238998578774222393711414813111189660921710136481490974657772192348561 : Int) * 1886201359836952431723748366675936992416044649362136466663933828764773952120604534463595316434977445678642292657491299295944732295825056676241 = (41348966196809515228799434424441475644488214682744294765228238998578774222393711414813111189660921710136481490974657772192348561 : Int) * 1886201359836952431723748366675936992416044649362136466663933828764773952120604534463595316434977445678642292657491299295944732295825056676241 := rfl
  have hBridge19 : (q11EdgeS002G001082P00LogP5 * (q11EdgeS002G001082P00LogY ^ 2)) = q11EdgeS002G001082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P00LogY ^ 2) 5 q11EdgeS002G001082P00LogP5 q11EdgeS002G001082P00LogP6 q11EdgeS002G001082P00LogP5_exact hBridge19
def q11EdgeS002G001082P00LogPositive : QI := ⟨((1684474303431 : Rat) / 1099511627776), ((210559287929 : Rat) / 137438953472)⟩
theorem q11EdgeS002G001082P00LogPositive_exact : logPos q11EdgeS002G001082P00LogArgument q11EdgeS002G001082P00LogK = q11EdgeS002G001082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G001082P00LogArgument q11EdgeS002G001082P00LogK q11EdgeS002G001082P00LogDown q11EdgeS002G001082P00LogUp q11EdgeS002G001082P00LogY q11EdgeS002G001082P00LogH0 q11EdgeS002G001082P00LogP6 q11EdgeS002G001082P00LogPositive
    q11EdgeS002G001082P00LogDown_exact q11EdgeS002G001082P00LogUp_exact q11EdgeS002G001082P00LogY_exact q11EdgeS002G001082P00LogH0_exact q11EdgeS002G001082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P00LogDown = N3.frac (318000551627) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G001082P00LogUp = N3.frac (1272002206509) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G001082P00LogY = N3.frac (43122644683) (592878458571) := rfl
  have hBridge7 : q11EdgeS002G001082P00LogH0 = N3.frac (32850690352648960837338259356399049890129741568701955945866557007944642034542615966517307756949652574248862379292095444) (32792678514403086284211562937835343086463203861409246565265931665479267429814969013652506532182478851499466167322737895) := rfl
  have hBridge8 : q11EdgeS002G001082P00LogP6 = N3.frac (41348966196809515228799434424441475644488214682744294765228238998578774222393711414813111189660921710136481490974657772192348561) (1886201359836952431723748366675936992416044649362136466663933828764773952120604534463595316434977445678642292657491299295944732295825056676241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (318000551627 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318000551626 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G001082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (592878458571 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 592878458570 rfl
  have hInt15 : (0 : Int) * 592878458571 ≤ (43122644683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43122644683 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G001082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32792678514403086284211562937835343086463203861409246565265931665479267429814969013652506532182478851499466167322737895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (19442072690033652018348463448638570504507245881462449215421341714529566885746983756556426327430856665970809913311670013067049248045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43122644683 : Int) * (32850690352648960837338259356399049890129741568701955945866557007944642034542615966517307756949652574248862379292095444 : Int) * (19442072690033652018348463448638570504507245881462449215421341714529566885746983756556426327430856665970809913311670013067049248045 : Int) = (1416608647668537106017719917707696490770855034437749479780722720386160406589207440745448487372699591879629967999179008902135124252 : Int) * 592878458571 * 32792678514403086284211562937835343086463203861409246565265931665479267429814969013652506532182478851499466167322737895 := rfl
  have hBridge21 : (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogH0) = N3.frac (1416608647668537106017719917707696490770855034437749479780722720386160406589207440745448487372699591879629967999179008902135124252) (19442072690033652018348463448638570504507245881462449215421341714529566885746983756556426327430856665970809913311670013067049248045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (19442072690033652018348463448638570504507245881462449215421341714529566885746983756556426327430856665970809913311670013067049248045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19442072690033652018348463448638570504507245881462449215421341714529566885746983756556426327430856665970809913311670013067049248045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1416608647668537106017719917707696490770855034437749479780722720386160406589207440745448487372699591879629967999179008902135124252 : Int) * (19442072690033652018348463448638570504507245881462449215421341714529566885746983756556426327430856665970809913311670013067049248045 : Int) = (2833217295337074212035439835415392981541710068875498959561445440772320813178414881490896974745399183759259935998358017804270248504 : Int) * 1 * 19442072690033652018348463448638570504507245881462449215421341714529566885746983756556426327430856665970809913311670013067049248045 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogH0)) = N3.frac (2833217295337074212035439835415392981541710068875498959561445440772320813178414881490896974745399183759259935998358017804270248504) (19442072690033652018348463448638570504507245881462449215421341714529566885746983756556426327430856665970809913311670013067049248045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1886201359836952431723748366675936992416044649362136466663933828764773952120604534463595316434977445678642292657491299295944732295825056676241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1118288154774656465606626052129108427140742268842535646727061415077201441676515773081449437522704410943104327486862912782423730434756001580888476678511611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43122644683 : Int) * (41348966196809515228799434424441475644488214682744294765228238998578774222393711414813111189660921710136481490974657772192348561 : Int) * (1118288154774656465606626052129108427140742268842535646727061415077201441676515773081449437522704410943104327486862912782423730434756001580888476678511611 : Int) = (1783076777314394573444995459356548364945463709145005794506354253733516222777963639074627016681519350156496210771106238467775004927289351163 : Int) * 592878458571 * 1886201359836952431723748366675936992416044649362136466663933828764773952120604534463595316434977445678642292657491299295944732295825056676241 := rfl
  have hBridge31 : (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogP6) = N3.frac (1783076777314394573444995459356548364945463709145005794506354253733516222777963639074627016681519350156496210771106238467775004927289351163) (1118288154774656465606626052129108427140742268842535646727061415077201441676515773081449437522704410943104327486862912782423730434756001580888476678511611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (592878458571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (43122644683 : Int) * (43122644683 : Int) * (351504866637524963362041 : Int) = (1859562484456268170489 : Int) * 592878458571 * 592878458571 := rfl
  have hBridge36 : (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogY) = N3.frac (1859562484456268170489) (351504866637524963362041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G001082P00LogY ^ 2) = (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogY) := pow_two q11EdgeS002G001082P00LogY
  have hBridge38 : (q11EdgeS002G001082P00LogY ^ 2) = N3.frac (1859562484456268170489) (351504866637524963362041) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 351504866637524963362041 - (1859562484456268170489 : Int) * 1) * (351504866637524963362041 : Int) = (349645304153068695191552 : Int) * 1 * 351504866637524963362041 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G001082P00LogY ^ 2)) = N3.frac (349645304153068695191552) (351504866637524963362041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1118288154774656465606626052129108427140742268842535646727061415077201441676515773081449437522704410943104327486862912782423730434756001580888476678511611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (351504866637524963362041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1112372086757381464691196099635917555134140684846844636476101680195073967060699387922922828850573703647973402937687212993310927265642501605417996718702592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (349645304153068695191552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1783076777314394573444995459356548364945463709145005794506354253733516222777963639074627016681519350156496210771106238467775004927289351163 : Int) * 351504866637524963362041 * (1112372086757381464691196099635917555134140684846844636476101680195073967060699387922922828850573703647973402937687212993310927265642501605417996718702592 : Int) = (1783076777314394573444995459356548364945463709145005794506354253733516222777963639074627016681519350156496210771106238467775004927289351163 : Int) * 1118288154774656465606626052129108427140742268842535646727061415077201441676515773081449437522704410943104327486862912782423730434756001580888476678511611 * (349645304153068695191552 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogP6) / ((1 : Rat) - (q11EdgeS002G001082P00LogY ^ 2))) = N3.frac (1783076777314394573444995459356548364945463709145005794506354253733516222777963639074627016681519350156496210771106238467775004927289351163) (1112372086757381464691196099635917555134140684846844636476101680195073967060699387922922828850573703647973402937687212993310927265642501605417996718702592) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1112372086757381464691196099635917555134140684846844636476101680195073967060699387922922828850573703647973402937687212993310927265642501605417996718702592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (556186043378690732345598049817958777567070342423422318238050840097536983530349693961461414425286851823986701468843606496655463632821250802708998359351296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1783076777314394573444995459356548364945463709145005794506354253733516222777963639074627016681519350156496210771106238467775004927289351163 : Int) * (556186043378690732345598049817958777567070342423422318238050840097536983530349693961461414425286851823986701468843606496655463632821250802708998359351296 : Int) = (1783076777314394573444995459356548364945463709145005794506354253733516222777963639074627016681519350156496210771106238467775004927289351163 : Int) * 1 * 1112372086757381464691196099635917555134140684846844636476101680195073967060699387922922828850573703647973402937687212993310927265642501605417996718702592 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogP6) / ((1 : Rat) - (q11EdgeS002G001082P00LogY ^ 2)))) = N3.frac (1783076777314394573444995459356548364945463709145005794506354253733516222777963639074627016681519350156496210771106238467775004927289351163) (556186043378690732345598049817958777567070342423422318238050840097536983530349693961461414425286851823986701468843606496655463632821250802708998359351296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G001082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G001082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G001082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G001082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1272002206509 : Int) * 274877906944 - (318000551627 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS002G001082P00LogUp - q11EdgeS002G001082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1272002206508 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (318000551627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1272002206508 : Int) = (1 : Int) * 1099511627776 * (318000551627 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G001082P00LogUp - q11EdgeS002G001082P00LogDown) / q11EdgeS002G001082P00LogDown) = N3.frac (1) (1272002206508) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (19442072690033652018348463448638570504507245881462449215421341714529566885746983756556426327430856665970809913311670013067049248045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (556186043378690732345598049817958777567070342423422318238050840097536983530349693961461414425286851823986701468843606496655463632821250802708998359351296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2780930216893453661727990249089793887835351712117111591190254200487684917651748469807307072126434259119933507344218032483277318164106254013544991796756480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2833217295337074212035439835415392981541710068875498959561445440772320813178414881490896974745399183759259935998358017804270248504 : Int) * 556186043378690732345598049817958777567070342423422318238050840097536983530349693961461414425286851823986701468843606496655463632821250802708998359351296 - (1783076777314394573444995459356548364945463709145005794506354253733516222777963639074627016681519350156496210771106238467775004927289351163 : Int) * 19442072690033652018348463448638570504507245881462449215421341714529566885746983756556426327430856665970809913311670013067049248045) * (2780930216893453661727990249089793887835351712117111591190254200487684917651748469807307072126434259119933507344218032483277318164106254013544991796756480 : Int) = (405254095756299890496189889265548828985990147847205044918299783757790157923974201595317159912118518547160196803305137831339637219854234464724864112014361 : Int) * 19442072690033652018348463448638570504507245881462449215421341714529566885746983756556426327430856665970809913311670013067049248045 * 556186043378690732345598049817958777567070342423422318238050840097536983530349693961461414425286851823986701468843606496655463632821250802708998359351296 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogP6) / ((1 : Rat) - (q11EdgeS002G001082P00LogY ^ 2))))) = N3.frac (405254095756299890496189889265548828985990147847205044918299783757790157923974201595317159912118518547160196803305137831339637219854234464724864112014361) (2780930216893453661727990249089793887835351712117111591190254200487684917651748469807307072126434259119933507344218032483277318164106254013544991796756480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G001082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2780930216893453661727990249089793887835351712117111591190254200487684917651748469807307072126434259119933507344218032483277318164106254013544991796756480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (265210172356934896633910202893237484725508853160582694167161388443726054921316954594355303967135835563653326734945109604194385353479981805185794048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((405254095756299890496189889265548828985990147847205044918299783757790157923974201595317159912118518547160196803305137831339637219854234464724864112014361 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2780930216893453661727990249089793887835351712117111591190254200487684917651748469807307072126434259119933507344218032483277318164106254013544991796756480) * (265210172356934896633910202893237484725508853160582694167161388443726054921316954594355303967135835563653326734945109604194385353479981805185794048000000000000000000000 : Int) = (406307408724175365848734883116701844319047729230207759557804907321821709435994998593601433252689859448875400194669134010110110660190547794310237066255820522196184915657 : Int) * 2780930216893453661727990249089793887835351712117111591190254200487684917651748469807307072126434259119933507344218032483277318164106254013544991796756480 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogP6) / ((1 : Rat) - (q11EdgeS002G001082P00LogY ^ 2))))) + ((q11EdgeS002G001082P00LogK : Rat) * L2.lo)) = N3.frac (406307408724175365848734883116701844319047729230207759557804907321821709435994998593601433252689859448875400194669134010110110660190547794310237066255820522196184915657) (265210172356934896633910202893237484725508853160582694167161388443726054921316954594355303967135835563653326734945109604194385353479981805185794048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (19442072690033652018348463448638570504507245881462449215421341714529566885746983756556426327430856665970809913311670013067049248045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (556186043378690732345598049817958777567070342423422318238050840097536983530349693961461414425286851823986701468843606496655463632821250802708998359351296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2780930216893453661727990249089793887835351712117111591190254200487684917651748469807307072126434259119933507344218032483277318164106254013544991796756480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2833217295337074212035439835415392981541710068875498959561445440772320813178414881490896974745399183759259935998358017804270248504 : Int) * 556186043378690732345598049817958777567070342423422318238050840097536983530349693961461414425286851823986701468843606496655463632821250802708998359351296 + (1783076777314394573444995459356548364945463709145005794506354253733516222777963639074627016681519350156496210771106238467775004927289351163 : Int) * 19442072690033652018348463448638570504507245881462449215421341714529566885746983756556426327430856665970809913311670013067049248045) * (2780930216893453661727990249089793887835351712117111591190254200487684917651748469807307072126434259119933507344218032483277318164106254013544991796756480 : Int) = (405254095756317721263963033211283278940583713330854499555391233815735221466511536757544939548509264817327011996806702793447348282238912214774137005525991 : Int) * 19442072690033652018348463448638570504507245881462449215421341714529566885746983756556426327430856665970809913311670013067049248045 * 556186043378690732345598049817958777567070342423422318238050840097536983530349693961461414425286851823986701468843606496655463632821250802708998359351296 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogP6) / ((1 : Rat) - (q11EdgeS002G001082P00LogY ^ 2))))) = N3.frac (405254095756317721263963033211283278940583713330854499555391233815735221466511536757544939548509264817327011996806702793447348282238912214774137005525991) (2780930216893453661727990249089793887835351712117111591190254200487684917651748469807307072126434259119933507344218032483277318164106254013544991796756480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2780930216893453661727990249089793887835351712117111591190254200487684917651748469807307072126434259119933507344218032483277318164106254013544991796756480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1272002206508 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2780930216893453661727990249089793887835351712117111591190254200487684917651748469807307072126434259119933507344218032483277318164106254013544991796756480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((405254095756317721263963033211283278940583713330854499555391233815735221466511536757544939548509264817327011996806702793447348282238912214774137005525991 : Int) * 1272002206508 + (1 : Int) * 2780930216893453661727990249089793887835351712117111591190254200487684917651748469807307072126434259119933507344218032483277318164106254013544991796756480) * (2780930216893453661727990249089793887835351712117111591190254200487684917651748469807307072126434259119933507344218032483277318164106254013544991796756480 : Int) = (405254095758503983365290578011353851688202000819929232864200563876217140575512570998109159981630654460656583644034263584763001983624808425916455558040551 : Int) * 2780930216893453661727990249089793887835351712117111591190254200487684917651748469807307072126434259119933507344218032483277318164106254013544991796756480 * 1272002206508 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogP6) / ((1 : Rat) - (q11EdgeS002G001082P00LogY ^ 2))))) + ((q11EdgeS002G001082P00LogUp - q11EdgeS002G001082P00LogDown) / q11EdgeS002G001082P00LogDown)) = N3.frac (405254095758503983365290578011353851688202000819929232864200563876217140575512570998109159981630654460656583644034263584763001983624808425916455558040551) (2780930216893453661727990249089793887835351712117111591190254200487684917651748469807307072126434259119933507344218032483277318164106254013544991796756480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G001082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2780930216893453661727990249089793887835351712117111591190254200487684917651748469807307072126434259119933507344218032483277318164106254013544991796756480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (265210172356934896633910202893237484725508853160582694167161388443726054921316954594355303967135835563653326734945109604194385353479981805185794048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((405254095758503983365290578011353851688202000819929232864200563876217140575512570998109159981630654460656583644034263584763001983624808425916455558040551 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2780930216893453661727990249089793887835351712117111591190254200487684917651748469807307072126434259119933507344218032483277318164106254013544991796756480) * (265210172356934896633910202893237484725508853160582694167161388443726054921316954594355303967135835563653326734945109604194385353479981805185794048000000000000000000000 : Int) = (406307408724385564525288852421701379882103514740357121713869082311775819184255389619503930535177312227988311512969571391059439252344002577383485555860236654934974472503 : Int) * 2780930216893453661727990249089793887835351712117111591190254200487684917651748469807307072126434259119933507344218032483277318164106254013544991796756480 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogP6) / ((1 : Rat) - (q11EdgeS002G001082P00LogY ^ 2))))) + ((q11EdgeS002G001082P00LogUp - q11EdgeS002G001082P00LogDown) / q11EdgeS002G001082P00LogDown)) + ((q11EdgeS002G001082P00LogK : Rat) * L2.hi)) = N3.frac (406307408724385564525288852421701379882103514740357121713869082311775819184255389619503930535177312227988311512969571391059439252344002577383485555860236654934974472503) (265210172356934896633910202893237484725508853160582694167161388443726054921316954594355303967135835563653326734945109604194385353479981805185794048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (265210172356934896633910202893237484725508853160582694167161388443726054921316954594355303967135835563653326734945109604194385353479981805185794048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1684474303431 : Int) * 265210172356934896633910202893237484725508853160582694167161388443726054921316954594355303967135835563653326734945109604194385353479981805185794048000000000000000000000 ≤ (406307408724175365848734883116701844319047729230207759557804907321821709435994998593601433252689859448875400194669134010110110660190547794310237066255820522196184915657 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3238398000935493527852076237479383446032598765609141552748921854733186348636759270234165878550707231573746655164828757218144558280815317962205306433615031125338488832 rfl
  have hInt114 : (406307408724175365848734883116701844319047729230207759557804907321821709435994998593601433252689859448875400194669134010110110660190547794310237066255820522196184915657 : Int) * 1099511627776 < ((1684474303431 : Int)+1) * 265210172356934896633910202893237484725508853160582694167161388443726054921316954594355303967135835563653326734945109604194385353479981805185794048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261971774355999403106058126655758101279476254394973552614412466588992868572680195324121138088585128332079580079780280846976240795199166487223588741566384968874661511167 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogP6) / ((1 : Rat) - (q11EdgeS002G001082P00LogY ^ 2))))) + ((q11EdgeS002G001082P00LogK : Rat) * L2.lo))) = N3.frac (1684474303431) 1099511627776 := root129_rdn_cert (1684474303431 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (265210172356934896633910202893237484725508853160582694167161388443726054921316954594355303967135835563653326734945109604194385353479981805185794048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1684474303432 : Int)-1) * 265210172356934896633910202893237484725508853160582694167161388443726054921316954594355303967135835563653326734945109604194385353479981805185794048000000000000000000000 < (406307408724385564525288852421701379882103514740357121713869082311775819184255389619503930535177312227988311512969571391059439252344002577383485555860236654934974472503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234354287015151210381830838096946798404672351867863134275700578705465307544954125801429869336922804114421709195519321290161634277161233963047201732135005694780483043327 rfl
  have hInt118 : (406307408724385564525288852421701379882103514740357121713869082311775819184255389619503930535177312227988311512969571391059439252344002577383485555860236654934974472503 : Int) * 1099511627776 ≤ (1684474303432 : Int) * 265210172356934896633910202893237484725508853160582694167161388443726054921316954594355303967135835563653326734945109604194385353479981805185794048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30855885341783686252079364796290686320836501292719559891460809738260747376362828792925434630213031449231617539425788314032751076318747842138592315864994305219516956672 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogP6) / ((1 : Rat) - (q11EdgeS002G001082P00LogY ^ 2))))) + ((q11EdgeS002G001082P00LogUp - q11EdgeS002G001082P00LogDown) / q11EdgeS002G001082P00LogDown)) + ((q11EdgeS002G001082P00LogK : Rat) * L2.hi))) = N3.frac (1684474303432) 1099511627776 := root129_rup_cert (1684474303432 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G001082P00LogPositive.lo = N3.frac (1684474303431) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G001082P00LogPositive.hi = N3.frac (210559287929) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1684474303431 : Int) * 1099511627776 = (1684474303431 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogP6) / ((1 : Rat) - (q11EdgeS002G001082P00LogY ^ 2))))) + ((q11EdgeS002G001082P00LogK : Rat) * L2.lo))) = q11EdgeS002G001082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1684474303432 : Int) * 137438953472 = (210559287929 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G001082P00LogY * q11EdgeS002G001082P00LogP6) / ((1 : Rat) - (q11EdgeS002G001082P00LogY ^ 2))))) + ((q11EdgeS002G001082P00LogUp - q11EdgeS002G001082P00LogDown) / q11EdgeS002G001082P00LogDown)) + ((q11EdgeS002G001082P00LogK : Rat) * L2.hi))) = q11EdgeS002G001082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G001082P00LogValue : QI := ⟨((1684474303431 : Rat) / 1099511627776), ((210559287929 : Rat) / 137438953472)⟩
theorem q11EdgeS002G001082P00LogValue_exact : logI q11EdgeS002G001082P00LogArgument = q11EdgeS002G001082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G001082P00LogArgument q11EdgeS002G001082P00LogK q11EdgeS002G001082P00LogPositive q11EdgeS002G001082P00LogValue q11EdgeS002G001082P00LogK_exact q11EdgeS002G001082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P00LogArgument = N3.frac (116596155698745796740703551164445515633302561) (25196267012908894844929516528876464025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25196267012908894844929516528876464025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25196267012908894844929516528876464024999999 rfl
  have hInt7 : (0 : Int) * 25196267012908894844929516528876464025000000 < (116596155698745796740703551164445515633302561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116596155698745796740703551164445515633302560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G001082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082P00LogPositive.lo = N3.frac (1684474303431) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G001082P00LogPositive.hi = N3.frac (210559287929) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G001082P00LogValue.lo = N3.frac (1684474303431) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G001082P00LogValue.hi = N3.frac (210559287929) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1684474303431 : Int) * 1099511627776 = (1684474303431 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G001082P00LogPositive.lo = q11EdgeS002G001082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (210559287929 : Int) * 137438953472 = (210559287929 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G001082P00LogPositive.hi = q11EdgeS002G001082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G001082P00AtanMagnitude : Rat := ((10774160749925925726831 : Rat) / 716669961350000000000)
def q11EdgeS002G001082P00AtanReduced : Rat := ((716669961350000000000 : Rat) / 10774160749925925726831)
def q11EdgeS002G001082P00AtanRatio : Rat := ((716669961350000000000 : Rat) / 10774160749925925726831)
def q11EdgeS002G001082P00AtanDown : Rat := ((18284184125 : Rat) / 274877906944)
def q11EdgeS002G001082P00AtanUp : Rat := ((73136736501 : Rat) / 1099511627776)
def q11EdgeS002G001082P00AtanIndex : Nat := 0
theorem q11EdgeS002G001082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G001082P00AtanArgument = q11EdgeS002G001082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G001082P00AtanArgument = N3.frac (10774160749925925726831) (716669961350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt5 : (0 : Int) * 716669961350000000000 ≤ (10774160749925925726831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10774160749925925726831 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G001082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G001082P00AtanMagnitude = N3.frac (10774160749925925726831) (716669961350000000000) := rfl
  have hInt8 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10774160749925925726831 : Int) * 716669961350000000000 = (10774160749925925726831 : Int) * 716669961350000000000 := rfl
  have hBridge11 : q11EdgeS002G001082P00AtanArgument = q11EdgeS002G001082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G001082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G001082P00AtanMagnitude = q11EdgeS002G001082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G001082P00AtanMagnitude = N3.frac (10774160749925925726831) (716669961350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt5 : (1 : Int) * 716669961350000000000 < (10774160749925925726831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10057490788575925726830 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G001082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10774160749925925726831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10774160749925925726831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 716669961350000000000 * (10774160749925925726831 : Int) = (716669961350000000000 : Int) * 1 * (10774160749925925726831 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G001082P00AtanMagnitude) = N3.frac (716669961350000000000) (10774160749925925726831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G001082P00AtanReduced = N3.frac (716669961350000000000) (10774160749925925726831) := rfl
  have hInt14 : (10774160749925925726831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10774160749925925726831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (716669961350000000000 : Int) * 10774160749925925726831 = (716669961350000000000 : Int) * 10774160749925925726831 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G001082P00AtanMagnitude) = q11EdgeS002G001082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G001082P00AtanIndex_exact : atIdx q11EdgeS002G001082P00AtanReduced = q11EdgeS002G001082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G001082P00AtanReduced = N3.frac (716669961350000000000) (10774160749925925726831) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10774160749925925726831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10774160749925925726830 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (716669961350000000000 : Int) * 8 < (1 : Int) * 10774160749925925726831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5040801059125925726830 rfl
  have hBridge13 : q11EdgeS002G001082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G001082P00AtanIndex]
theorem q11EdgeS002G001082P00AtanRatio_exact : (q11EdgeS002G001082P00AtanReduced - (q11EdgeS002G001082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G001082P00AtanReduced * ((q11EdgeS002G001082P00AtanIndex : Rat) / 4)) = q11EdgeS002G001082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G001082P00AtanReduced = N3.frac (716669961350000000000) (10774160749925925726831) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G001082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G001082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G001082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G001082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10774160749925925726831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10774160749925925726831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((716669961350000000000 : Int) * 1 - (0 : Int) * 10774160749925925726831) * (10774160749925925726831 : Int) = (716669961350000000000 : Int) * 10774160749925925726831 * 1 := rfl
  have hBridge16 : (q11EdgeS002G001082P00AtanReduced - ((q11EdgeS002G001082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (716669961350000000000) (10774160749925925726831) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10774160749925925726831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (716669961350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10774160749925925726831 * 1 := rfl
  have hBridge22 : (q11EdgeS002G001082P00AtanReduced * ((q11EdgeS002G001082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G001082P00AtanReduced * ((q11EdgeS002G001082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10774160749925925726831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10774160749925925726831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (716669961350000000000 : Int) * 1 * (10774160749925925726831 : Int) = (716669961350000000000 : Int) * 10774160749925925726831 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082P00AtanReduced - ((q11EdgeS002G001082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082P00AtanReduced * ((q11EdgeS002G001082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (716669961350000000000) (10774160749925925726831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G001082P00AtanRatio = N3.frac (716669961350000000000) (10774160749925925726831) := rfl
  have hInt35 : (10774160749925925726831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10774160749925925726831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (716669961350000000000 : Int) * 10774160749925925726831 = (716669961350000000000 : Int) * 10774160749925925726831 := rfl
  have hBridge38 : ((q11EdgeS002G001082P00AtanReduced - ((q11EdgeS002G001082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082P00AtanReduced * ((q11EdgeS002G001082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G001082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G001082P00AtanDown_exact : rdn q11EdgeS002G001082P00AtanRatio = q11EdgeS002G001082P00AtanDown := by
  have hBridge1 : q11EdgeS002G001082P00AtanRatio = N3.frac (716669961350000000000) (10774160749925925726831) := rfl
  have hInt2 : 0 < (10774160749925925726831 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (73136736500 : Int) * 10774160749925925726831 ≤ (716669961350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6126682055790172968500 rfl
  have hInt4 : (716669961350000000000 : Int) * 1099511627776 < ((73136736500 : Int)+1) * 10774160749925925726831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4647478694135752758330 rfl
  have hBridge5 : (rdn q11EdgeS002G001082P00AtanRatio) = N3.frac (73136736500) 1099511627776 := root129_rdn_cert (73136736500 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082P00AtanDown = N3.frac (18284184125) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73136736500 : Int) * 274877906944 = (18284184125 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G001082P00AtanRatio) = q11EdgeS002G001082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G001082P00AtanUp_exact : rup q11EdgeS002G001082P00AtanRatio = q11EdgeS002G001082P00AtanUp := by
  have hBridge1 : q11EdgeS002G001082P00AtanRatio = N3.frac (716669961350000000000) (10774160749925925726831) := rfl
  have hInt2 : 0 < (10774160749925925726831 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((73136736501 : Int)-1) * 10774160749925925726831 < (716669961350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6126682055790172968499 rfl
  have hInt4 : (716669961350000000000 : Int) * 1099511627776 ≤ (73136736501 : Int) * 10774160749925925726831 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4647478694135752758331 rfl
  have hBridge5 : (rup q11EdgeS002G001082P00AtanRatio) = N3.frac (73136736501) 1099511627776 := root129_rup_cert (73136736501 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082P00AtanUp = N3.frac (73136736501) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73136736501 : Int) * 1099511627776 = (73136736501 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G001082P00AtanRatio) = q11EdgeS002G001082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G001082P00AtanH0 : Rat := ((1704089062314636624422139192516894679812672838875321908936020158180073784678420972074480566365767148035062254177679593 : Rat) / (693 * 2 ^ 380))
def q11EdgeS002G001082P00AtanH1 : Rat := ((7508960652912257871425591334359743875340067755893135954462867031252028866363988845594508711071 : Rat) / (693 * 2 ^ 304))
def q11EdgeS002G001082P00AtanH2 : Rat := ((297990380654300236769890438893405775995690370410649377628988214334635133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G001082P00AtanH3 : Rat := ((563252118662837857129502258783601273048056522479 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G001082P00AtanH4 : Rat := ((828127698483005439469871 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G001082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082P00AtanP1 : Rat := ((334311389116902015625 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G001082P00AtanP2 : Rat := ((111764104893272671454652987507187744140625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G001082P00AtanP3 : Rat := ((37364013160277132686293191562304917251947146543460845947265625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G001082P00AtanP4 : Rat := ((12491215142594456303567401127060481831376201113132401662643216400206089019775390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G001082P00AtanP5 : Rat := ((4175955486078833978320237259745771237852908633046208618524709498040570768875907779671251773834228515625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G001082P00AtanP6 : Rat := ((1396069479441362764275526724830535856795362595578925620914832034381221246284227409364851778824422523030079901218414306640625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G001082P00AtanH6_exact : hsum (-q11EdgeS002G001082P00AtanDown ^ 2) 6 0 = q11EdgeS002G001082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G001082P00AtanDown = N3.frac (18284184125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18284184125 : Int) * (18284184125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (334311389116902015625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanDown) = N3.frac (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P00AtanDown ^ 2) = (q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanDown) := pow_two q11EdgeS002G001082P00AtanDown
  have hBridge8 : (q11EdgeS002G001082P00AtanDown ^ 2) = N3.frac (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P00AtanDown ^ 2)) = N3.frac (-334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G001082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G001082P00AtanH5_exact : hsum (-q11EdgeS002G001082P00AtanDown ^ 2) 5 1 = q11EdgeS002G001082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G001082P00AtanDown = N3.frac (18284184125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18284184125 : Int) * (18284184125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (334311389116902015625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanDown) = N3.frac (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P00AtanDown ^ 2) = (q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanDown) := pow_two q11EdgeS002G001082P00AtanDown
  have hBridge8 : (q11EdgeS002G001082P00AtanDown ^ 2) = N3.frac (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P00AtanDown ^ 2)) = N3.frac (-334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-334311389116902015625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P00AtanDown ^ 2)) * q11EdgeS002G001082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082P00AtanDown ^ 2)) * q11EdgeS002G001082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082P00AtanDown ^ 2)) * q11EdgeS002G001082P00AtanH6)) = q11EdgeS002G001082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P00AtanDown ^ 2) 5 0 q11EdgeS002G001082P00AtanH6 q11EdgeS002G001082P00AtanH5 q11EdgeS002G001082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8e2fce7899f453e2 : q11EdgeS002G001082P00AtanH4 = N3.frac (828127698483005439469871) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G001082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P00AtanH4_exact : hsum (-q11EdgeS002G001082P00AtanDown ^ 2) 4 2 = q11EdgeS002G001082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G001082P00AtanDown = N3.frac (18284184125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18284184125 : Int) * (18284184125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (334311389116902015625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanDown) = N3.frac (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P00AtanDown ^ 2) = (q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanDown) := pow_two q11EdgeS002G001082P00AtanDown
  have hBridge8 : (q11EdgeS002G001082P00AtanDown ^ 2) = N3.frac (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P00AtanDown ^ 2)) = N3.frac (-334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P00AtanH4 = N3.frac (828127698483005439469871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8e2fce7899f453e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-334311389116902015625 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-334311389116902015625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P00AtanDown ^ 2)) * q11EdgeS002G001082P00AtanH5) = N3.frac (-334311389116902015625) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-334311389116902015625 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828127698483005439469871 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082P00AtanDown ^ 2)) * q11EdgeS002G001082P00AtanH5)) = N3.frac (828127698483005439469871) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828127698483005439469871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828127698483005439469871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082P00AtanDown ^ 2)) * q11EdgeS002G001082P00AtanH5)) = q11EdgeS002G001082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P00AtanDown ^ 2) 4 1 q11EdgeS002G001082P00AtanH5 q11EdgeS002G001082P00AtanH4 q11EdgeS002G001082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_03619de9fa73b7bb : q11EdgeS002G001082P00AtanH3 = N3.frac (563252118662837857129502258783601273048056522479) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G001082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P00AtanH3_exact : hsum (-q11EdgeS002G001082P00AtanDown ^ 2) 3 3 = q11EdgeS002G001082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G001082P00AtanDown = N3.frac (18284184125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18284184125 : Int) * (18284184125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (334311389116902015625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanDown) = N3.frac (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P00AtanDown ^ 2) = (q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanDown) := pow_two q11EdgeS002G001082P00AtanDown
  have hBridge8 : (q11EdgeS002G001082P00AtanDown ^ 2) = N3.frac (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P00AtanDown ^ 2)) = N3.frac (-334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P00AtanH3 = N3.frac (563252118662837857129502258783601273048056522479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_03619de9fa73b7bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P00AtanH4 = N3.frac (828127698483005439469871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8e2fce7899f453e2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-334311389116902015625 : Int) * (828127698483005439469871 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-276852521246036538511283588342685851358734375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P00AtanDown ^ 2)) * q11EdgeS002G001082P00AtanH4) = N3.frac (-276852521246036538511283588342685851358734375) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-276852521246036538511283588342685851358734375 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563252118662837857129502258783601273048056522479 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082P00AtanDown ^ 2)) * q11EdgeS002G001082P00AtanH4)) = N3.frac (563252118662837857129502258783601273048056522479) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563252118662837857129502258783601273048056522479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563252118662837857129502258783601273048056522479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082P00AtanDown ^ 2)) * q11EdgeS002G001082P00AtanH4)) = q11EdgeS002G001082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P00AtanDown ^ 2) 3 2 q11EdgeS002G001082P00AtanH4 q11EdgeS002G001082P00AtanH3 q11EdgeS002G001082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1a2ce9f784bfcae4 : q11EdgeS002G001082P00AtanH2 = N3.frac (297990380654300236769890438893405775995690370410649377628988214334635133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G001082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P00AtanH2_exact : hsum (-q11EdgeS002G001082P00AtanDown ^ 2) 2 4 = q11EdgeS002G001082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G001082P00AtanDown = N3.frac (18284184125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18284184125 : Int) * (18284184125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (334311389116902015625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanDown) = N3.frac (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P00AtanDown ^ 2) = (q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanDown) := pow_two q11EdgeS002G001082P00AtanDown
  have hBridge8 : (q11EdgeS002G001082P00AtanDown ^ 2) = N3.frac (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P00AtanDown ^ 2)) = N3.frac (-334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P00AtanH2 = N3.frac (297990380654300236769890438893405775995690370410649377628988214334635133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1a2ce9f784bfcae4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P00AtanH3 = N3.frac (563252118662837857129502258783601273048056522479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_03619de9fa73b7bb
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-334311389116902015625 : Int) * (563252118662837857129502258783601273048056522479 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-188301598213211454675484878293577782719657389296098008297723221734375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P00AtanDown ^ 2)) * q11EdgeS002G001082P00AtanH3) = N3.frac (-188301598213211454675484878293577782719657389296098008297723221734375) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-188301598213211454675484878293577782719657389296098008297723221734375 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297990380654300236769890438893405775995690370410649377628988214334635133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082P00AtanDown ^ 2)) * q11EdgeS002G001082P00AtanH3)) = N3.frac (297990380654300236769890438893405775995690370410649377628988214334635133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297990380654300236769890438893405775995690370410649377628988214334635133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297990380654300236769890438893405775995690370410649377628988214334635133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082P00AtanDown ^ 2)) * q11EdgeS002G001082P00AtanH3)) = q11EdgeS002G001082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P00AtanDown ^ 2) 2 3 q11EdgeS002G001082P00AtanH3 q11EdgeS002G001082P00AtanH2 q11EdgeS002G001082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1ae6ac7bf79838bd : q11EdgeS002G001082P00AtanH1 = N3.frac (7508960652912257871425591334359743875340067755893135954462867031252028866363988845594508711071) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G001082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P00AtanH1_exact : hsum (-q11EdgeS002G001082P00AtanDown ^ 2) 1 5 = q11EdgeS002G001082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G001082P00AtanDown = N3.frac (18284184125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18284184125 : Int) * (18284184125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (334311389116902015625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanDown) = N3.frac (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P00AtanDown ^ 2) = (q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanDown) := pow_two q11EdgeS002G001082P00AtanDown
  have hBridge8 : (q11EdgeS002G001082P00AtanDown ^ 2) = N3.frac (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P00AtanDown ^ 2)) = N3.frac (-334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P00AtanH1 = N3.frac (7508960652912257871425591334359743875340067755893135954462867031252028866363988845594508711071) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1ae6ac7bf79838bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P00AtanH2 = N3.frac (297990380654300236769890438893405775995690370410649377628988214334635133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1a2ce9f784bfcae4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-334311389116902015625 : Int) * (297990380654300236769890438893405775995690370410649377628988214334635133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-19924315620002703422583930001317807906159427096164427888308069561764417561303620459327990625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P00AtanDown ^ 2)) * q11EdgeS002G001082P00AtanH2) = N3.frac (-19924315620002703422583930001317807906159427096164427888308069561764417561303620459327990625) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-19924315620002703422583930001317807906159427096164427888308069561764417561303620459327990625 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7508960652912257871425591334359743875340067755893135954462867031252028866363988845594508711071 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082P00AtanDown ^ 2)) * q11EdgeS002G001082P00AtanH2)) = N3.frac (7508960652912257871425591334359743875340067755893135954462867031252028866363988845594508711071) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7508960652912257871425591334359743875340067755893135954462867031252028866363988845594508711071 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7508960652912257871425591334359743875340067755893135954462867031252028866363988845594508711071 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082P00AtanDown ^ 2)) * q11EdgeS002G001082P00AtanH2)) = q11EdgeS002G001082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P00AtanDown ^ 2) 1 4 q11EdgeS002G001082P00AtanH2 q11EdgeS002G001082P00AtanH1 q11EdgeS002G001082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_12e359487cb654a8 : q11EdgeS002G001082P00AtanH0 = N3.frac (1704089062314636624422139192516894679812672838875321908936020158180073784678420972074480566365767148035062254177679593) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G001082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P00AtanH0_exact : hsum (-q11EdgeS002G001082P00AtanDown ^ 2) 0 6 = q11EdgeS002G001082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G001082P00AtanDown = N3.frac (18284184125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18284184125 : Int) * (18284184125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (334311389116902015625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanDown) = N3.frac (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P00AtanDown ^ 2) = (q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanDown) := pow_two q11EdgeS002G001082P00AtanDown
  have hBridge8 : (q11EdgeS002G001082P00AtanDown ^ 2) = N3.frac (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P00AtanDown ^ 2)) = N3.frac (-334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P00AtanH0 = N3.frac (1704089062314636624422139192516894679812672838875321908936020158180073784678420972074480566365767148035062254177679593) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_12e359487cb654a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P00AtanH1 = N3.frac (7508960652912257871425591334359743875340067755893135954462867031252028866363988845594508711071) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1ae6ac7bf79838bd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-334311389116902015625 : Int) * (7508960652912257871425591334359743875340067755893135954462867031252028866363988845594508711071 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-2510331066699256459696731820575593119843368276712749869490299891319039549551962532399840798935760657374820652484375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P00AtanDown ^ 2)) * q11EdgeS002G001082P00AtanH1) = N3.frac (-2510331066699256459696731820575593119843368276712749869490299891319039549551962532399840798935760657374820652484375) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-2510331066699256459696731820575593119843368276712749869490299891319039549551962532399840798935760657374820652484375 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1704089062314636624422139192516894679812672838875321908936020158180073784678420972074480566365767148035062254177679593 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082P00AtanDown ^ 2)) * q11EdgeS002G001082P00AtanH1)) = N3.frac (1704089062314636624422139192516894679812672838875321908936020158180073784678420972074480566365767148035062254177679593) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1704089062314636624422139192516894679812672838875321908936020158180073784678420972074480566365767148035062254177679593 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1704089062314636624422139192516894679812672838875321908936020158180073784678420972074480566365767148035062254177679593 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082P00AtanDown ^ 2)) * q11EdgeS002G001082P00AtanH1)) = q11EdgeS002G001082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P00AtanDown ^ 2) 0 5 q11EdgeS002G001082P00AtanH1 q11EdgeS002G001082P00AtanH0 q11EdgeS002G001082P00AtanH1_exact hBridge33
theorem q11EdgeS002G001082P00AtanP0_exact : (q11EdgeS002G001082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G001082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G001082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5404bc61a37e5a0c : q11EdgeS002G001082P00AtanP1 = N3.frac (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G001082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P00AtanP1_exact : (q11EdgeS002G001082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G001082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G001082P00AtanP1 = N3.frac (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5404bc61a37e5a0c
  have hBridge2 : q11EdgeS002G001082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082P00AtanDown = N3.frac (18284184125) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18284184125 : Int) * (18284184125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (334311389116902015625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanDown) = N3.frac (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P00AtanDown ^ 2) = (q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanDown) := pow_two q11EdgeS002G001082P00AtanDown
  have hBridge10 : (q11EdgeS002G001082P00AtanDown ^ 2) = N3.frac (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (334311389116902015625 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (334311389116902015625 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P00AtanP0 * (q11EdgeS002G001082P00AtanDown ^ 2)) = N3.frac (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (334311389116902015625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (334311389116902015625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P00AtanP0 * (q11EdgeS002G001082P00AtanDown ^ 2)) = q11EdgeS002G001082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P00AtanDown ^ 2) 0 q11EdgeS002G001082P00AtanP0 q11EdgeS002G001082P00AtanP1 q11EdgeS002G001082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6542f69c366b493a : q11EdgeS002G001082P00AtanP2 = N3.frac (111764104893272671454652987507187744140625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G001082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P00AtanP2_exact : (q11EdgeS002G001082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G001082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G001082P00AtanP2 = N3.frac (111764104893272671454652987507187744140625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6542f69c366b493a
  have hBridge2 : q11EdgeS002G001082P00AtanP1 = N3.frac (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5404bc61a37e5a0c
  have hBridge3 : q11EdgeS002G001082P00AtanDown = N3.frac (18284184125) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18284184125 : Int) * (18284184125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (334311389116902015625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanDown) = N3.frac (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P00AtanDown ^ 2) = (q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanDown) := pow_two q11EdgeS002G001082P00AtanDown
  have hBridge10 : (q11EdgeS002G001082P00AtanDown ^ 2) = N3.frac (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (334311389116902015625 : Int) * (334311389116902015625 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (111764104893272671454652987507187744140625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P00AtanP1 * (q11EdgeS002G001082P00AtanDown ^ 2)) = N3.frac (111764104893272671454652987507187744140625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (111764104893272671454652987507187744140625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (111764104893272671454652987507187744140625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P00AtanP1 * (q11EdgeS002G001082P00AtanDown ^ 2)) = q11EdgeS002G001082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P00AtanDown ^ 2) 1 q11EdgeS002G001082P00AtanP1 q11EdgeS002G001082P00AtanP2 q11EdgeS002G001082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_429ab2f739da23d0 : q11EdgeS002G001082P00AtanP3 = N3.frac (37364013160277132686293191562304917251947146543460845947265625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G001082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P00AtanP3_exact : (q11EdgeS002G001082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G001082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G001082P00AtanP3 = N3.frac (37364013160277132686293191562304917251947146543460845947265625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_429ab2f739da23d0
  have hBridge2 : q11EdgeS002G001082P00AtanP2 = N3.frac (111764104893272671454652987507187744140625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6542f69c366b493a
  have hBridge3 : q11EdgeS002G001082P00AtanDown = N3.frac (18284184125) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18284184125 : Int) * (18284184125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (334311389116902015625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanDown) = N3.frac (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P00AtanDown ^ 2) = (q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanDown) := pow_two q11EdgeS002G001082P00AtanDown
  have hBridge10 : (q11EdgeS002G001082P00AtanDown ^ 2) = N3.frac (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (111764104893272671454652987507187744140625 : Int) * (334311389116902015625 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (37364013160277132686293191562304917251947146543460845947265625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P00AtanP2 * (q11EdgeS002G001082P00AtanDown ^ 2)) = N3.frac (37364013160277132686293191562304917251947146543460845947265625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37364013160277132686293191562304917251947146543460845947265625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (37364013160277132686293191562304917251947146543460845947265625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P00AtanP2 * (q11EdgeS002G001082P00AtanDown ^ 2)) = q11EdgeS002G001082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P00AtanDown ^ 2) 2 q11EdgeS002G001082P00AtanP2 q11EdgeS002G001082P00AtanP3 q11EdgeS002G001082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f2df7c80a4fd82e1 : q11EdgeS002G001082P00AtanP4 = N3.frac (12491215142594456303567401127060481831376201113132401662643216400206089019775390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G001082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P00AtanP4_exact : (q11EdgeS002G001082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G001082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G001082P00AtanP4 = N3.frac (12491215142594456303567401127060481831376201113132401662643216400206089019775390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f2df7c80a4fd82e1
  have hBridge2 : q11EdgeS002G001082P00AtanP3 = N3.frac (37364013160277132686293191562304917251947146543460845947265625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_429ab2f739da23d0
  have hBridge3 : q11EdgeS002G001082P00AtanDown = N3.frac (18284184125) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18284184125 : Int) * (18284184125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (334311389116902015625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanDown) = N3.frac (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P00AtanDown ^ 2) = (q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanDown) := pow_two q11EdgeS002G001082P00AtanDown
  have hBridge10 : (q11EdgeS002G001082P00AtanDown ^ 2) = N3.frac (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37364013160277132686293191562304917251947146543460845947265625 : Int) * (334311389116902015625 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (12491215142594456303567401127060481831376201113132401662643216400206089019775390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P00AtanP3 * (q11EdgeS002G001082P00AtanDown ^ 2)) = N3.frac (12491215142594456303567401127060481831376201113132401662643216400206089019775390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12491215142594456303567401127060481831376201113132401662643216400206089019775390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (12491215142594456303567401127060481831376201113132401662643216400206089019775390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P00AtanP3 * (q11EdgeS002G001082P00AtanDown ^ 2)) = q11EdgeS002G001082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P00AtanDown ^ 2) 3 q11EdgeS002G001082P00AtanP3 q11EdgeS002G001082P00AtanP4 q11EdgeS002G001082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9dc1433fb0e0f4d6 : q11EdgeS002G001082P00AtanP5 = N3.frac (4175955486078833978320237259745771237852908633046208618524709498040570768875907779671251773834228515625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G001082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P00AtanP5_exact : (q11EdgeS002G001082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G001082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G001082P00AtanP5 = N3.frac (4175955486078833978320237259745771237852908633046208618524709498040570768875907779671251773834228515625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9dc1433fb0e0f4d6
  have hBridge2 : q11EdgeS002G001082P00AtanP4 = N3.frac (12491215142594456303567401127060481831376201113132401662643216400206089019775390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f2df7c80a4fd82e1
  have hBridge3 : q11EdgeS002G001082P00AtanDown = N3.frac (18284184125) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18284184125 : Int) * (18284184125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (334311389116902015625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanDown) = N3.frac (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P00AtanDown ^ 2) = (q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanDown) := pow_two q11EdgeS002G001082P00AtanDown
  have hBridge10 : (q11EdgeS002G001082P00AtanDown ^ 2) = N3.frac (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12491215142594456303567401127060481831376201113132401662643216400206089019775390625 : Int) * (334311389116902015625 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (4175955486078833978320237259745771237852908633046208618524709498040570768875907779671251773834228515625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P00AtanP4 * (q11EdgeS002G001082P00AtanDown ^ 2)) = N3.frac (4175955486078833978320237259745771237852908633046208618524709498040570768875907779671251773834228515625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4175955486078833978320237259745771237852908633046208618524709498040570768875907779671251773834228515625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (4175955486078833978320237259745771237852908633046208618524709498040570768875907779671251773834228515625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P00AtanP4 * (q11EdgeS002G001082P00AtanDown ^ 2)) = q11EdgeS002G001082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P00AtanDown ^ 2) 4 q11EdgeS002G001082P00AtanP4 q11EdgeS002G001082P00AtanP5 q11EdgeS002G001082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c03d3353a4dbbe62 : q11EdgeS002G001082P00AtanP6 = N3.frac (1396069479441362764275526724830535856795362595578925620914832034381221246284227409364851778824422523030079901218414306640625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G001082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P00AtanP6_exact : (q11EdgeS002G001082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G001082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G001082P00AtanP6 = N3.frac (1396069479441362764275526724830535856795362595578925620914832034381221246284227409364851778824422523030079901218414306640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c03d3353a4dbbe62
  have hBridge2 : q11EdgeS002G001082P00AtanP5 = N3.frac (4175955486078833978320237259745771237852908633046208618524709498040570768875907779671251773834228515625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9dc1433fb0e0f4d6
  have hBridge3 : q11EdgeS002G001082P00AtanDown = N3.frac (18284184125) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18284184125 : Int) * (18284184125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (334311389116902015625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanDown) = N3.frac (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P00AtanDown ^ 2) = (q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanDown) := pow_two q11EdgeS002G001082P00AtanDown
  have hBridge10 : (q11EdgeS002G001082P00AtanDown ^ 2) = N3.frac (334311389116902015625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4175955486078833978320237259745771237852908633046208618524709498040570768875907779671251773834228515625 : Int) * (334311389116902015625 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1396069479441362764275526724830535856795362595578925620914832034381221246284227409364851778824422523030079901218414306640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P00AtanP5 * (q11EdgeS002G001082P00AtanDown ^ 2)) = N3.frac (1396069479441362764275526724830535856795362595578925620914832034381221246284227409364851778824422523030079901218414306640625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1396069479441362764275526724830535856795362595578925620914832034381221246284227409364851778824422523030079901218414306640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1396069479441362764275526724830535856795362595578925620914832034381221246284227409364851778824422523030079901218414306640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P00AtanP5 * (q11EdgeS002G001082P00AtanDown ^ 2)) = q11EdgeS002G001082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P00AtanDown ^ 2) 5 q11EdgeS002G001082P00AtanP5 q11EdgeS002G001082P00AtanP6 q11EdgeS002G001082P00AtanP5_exact hBridge19
def q11EdgeS002G001082P00AtanSeries : QI := ⟨((30604895276415951291595483340956911267587394658210918194560706512245773701073596671770048941181487620931150648797644102328480946466930490683789567803375 : Rat) / (9009 * 2 ^ 494)), ((30604895276835064434919046150189865376170404029992064208344768782510647360777819013320796722202655723584618710665602934327020166543582224989628929982481 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS002G001082P00AtanShifted : QI := ⟨((30604895276415951291595483340956911267587394658210918194560706512245773701073596671770048941181487620931150648797644102328480946466930490683789567803375 : Rat) / (9009 * 2 ^ 494)), ((30604895276835064434919046150189865376170404029992064208344768782510647360777819013320796722202655723584618710665602934327020166543582224989628929982481 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS002G001082P00AtanPositive : QI := ⟨((66107560186391397917436239573536285057341992512262405464711039440728057738065157664365590967504389191663172922302942873572601586968712402008282083926128006409063696063 : Rat) / (859165191650390625 * 2 ^ 494)), ((66107560186431367661701554360750669692856097965884139470957633968480698235247981515377490386401426882383938002260740576729621501314798865927838091461246156419898603841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G001082P00AtanValue : QI := ⟨((413519917633 : Rat) / 274877906944), ((827039835267 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5cf4869f04363fb8 : q11EdgeS002G001082P00AtanSeries.lo = N3.frac (30604895276415951291595483340956911267587394658210918194560706512245773701073596671770048941181487620931150648797644102328480946466930490683789567803375) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G001082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2031c730d7d23411 : q11EdgeS002G001082P00AtanSeries.hi = N3.frac (30604895276835064434919046150189865376170404029992064208344768782510647360777819013320796722202655723584618710665602934327020166543582224989628929982481) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G001082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P00AtanSeries_exact : atser q11EdgeS002G001082P00AtanRatio = q11EdgeS002G001082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G001082P00AtanRatio q11EdgeS002G001082P00AtanDown q11EdgeS002G001082P00AtanUp q11EdgeS002G001082P00AtanH0 q11EdgeS002G001082P00AtanP6 q11EdgeS002G001082P00AtanSeries
    q11EdgeS002G001082P00AtanDown_exact q11EdgeS002G001082P00AtanUp_exact q11EdgeS002G001082P00AtanH0_exact q11EdgeS002G001082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P00AtanDown = N3.frac (18284184125) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G001082P00AtanUp = N3.frac (73136736501) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G001082P00AtanH0 = N3.frac (1704089062314636624422139192516894679812672838875321908936020158180073784678420972074480566365767148035062254177679593) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_12e359487cb654a8
  have hBridge7 : q11EdgeS002G001082P00AtanP6 = N3.frac (1396069479441362764275526724830535856795362595578925620914832034381221246284227409364851778824422523030079901218414306640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c03d3353a4dbbe62
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (18284184125 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18284184125 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G001082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (18284184125 : Int) * (1704089062314636624422139192516894679812672838875321908936020158180073784678420972074480566365767148035062254177679593 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (31157878180759414723402864722357724498927830694382843701632675416876093985145852967671285889165968631549210211222244143667061125 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanH0) = N3.frac (31157878180759414723402864722357724498927830694382843701632675416876093985145852967671285889165968631549210211222244143667061125) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18284184125 : Int) * (1396069479441362764275526724830535856795362595578925620914832034381221246284227409364851778824422523030079901218414306640625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (25525991413398778922932702868159727028061042143702987022486739860074579709422786036198699227359517457879033827339299023151397705078125 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanP6) = N3.frac (25525991413398778922932702868159727028061042143702987022486739860074579709422786036198699227359517457879033827339299023151397705078125) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (25525991413398778922932702868159727028061042143702987022486739860074579709422786036198699227359517457879033827339299023151397705078125 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (25525991413398778922932702868159727028061042143702987022486739860074579709422786036198699227359517457879033827339299023151397705078125 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanP6) / (13 : Rat)) = N3.frac (25525991413398778922932702868159727028061042143702987022486739860074579709422786036198699227359517457879033827339299023151397705078125) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((31157878180759414723402864722357724498927830694382843701632675416876093985145852967671285889165968631549210211222244143667061125 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (25525991413398778922932702868159727028061042143702987022486739860074579709422786036198699227359517457879033827339299023151397705078125 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (30604895276415951291595483340956911267587394658210918194560706512245773701073596671770048941181487620931150648797644102328480946466930490683789567803375 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanH0) - ((q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanP6) / (13 : Rat))) = N3.frac (30604895276415951291595483340956911267587394658210918194560706512245773701073596671770048941181487620931150648797644102328480946466930490683789567803375) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((31157878180759414723402864722357724498927830694382843701632675416876093985145852967671285889165968631549210211222244143667061125 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (25525991413398778922932702868159727028061042143702987022486739860074579709422786036198699227359517457879033827339299023151397705078125 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (30604895276415986670619582311664498452313569927592579087165117684585786867695042735137526201162933792328279769088840722669365638735376578521008806084625 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanH0) + ((q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanP6) / (13 : Rat))) = N3.frac (30604895276415986670619582311664498452313569927592579087165117684585786867695042735137526201162933792328279769088840722669365638735376578521008806084625) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((73136736501 : Int) * 274877906944 - (18284184125 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G001082P00AtanUp - q11EdgeS002G001082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((30604895276415986670619582311664498452313569927592579087165117684585786867695042735137526201162933792328279769088840722669365638735376578521008806084625 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (30604895276835064434919046150189865376170404029992064208344768782510647360777819013320796722202655723584618710665602934327020166543582224989628929982481 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanH0) + ((q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G001082P00AtanUp - q11EdgeS002G001082P00AtanDown)) = N3.frac (30604895276835064434919046150189865376170404029992064208344768782510647360777819013320796722202655723584618710665602934327020166543582224989628929982481) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G001082P00AtanSeries.lo = N3.frac (30604895276415951291595483340956911267587394658210918194560706512245773701073596671770048941181487620931150648797644102328480946466930490683789567803375) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5cf4869f04363fb8
  have hBridge52 : q11EdgeS002G001082P00AtanSeries.hi = N3.frac (30604895276835064434919046150189865376170404029992064208344768782510647360777819013320796722202655723584618710665602934327020166543582224989628929982481) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2031c730d7d23411
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (30604895276415951291595483340956911267587394658210918194560706512245773701073596671770048941181487620931150648797644102328480946466930490683789567803375 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (30604895276415951291595483340956911267587394658210918194560706512245773701073596671770048941181487620931150648797644102328480946466930490683789567803375 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanH0) - ((q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanP6) / (13 : Rat))) = q11EdgeS002G001082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (30604895276835064434919046150189865376170404029992064208344768782510647360777819013320796722202655723584618710665602934327020166543582224989628929982481 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (30604895276835064434919046150189865376170404029992064208344768782510647360777819013320796722202655723584618710665602934327020166543582224989628929982481 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanH0) + ((q11EdgeS002G001082P00AtanDown * q11EdgeS002G001082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G001082P00AtanUp - q11EdgeS002G001082P00AtanDown)) = q11EdgeS002G001082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3f7d242124517b96 : q11EdgeS002G001082P00AtanShifted.lo = N3.frac (30604895276415951291595483340956911267587394658210918194560706512245773701073596671770048941181487620931150648797644102328480946466930490683789567803375) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G001082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a80b03fe0ddc9b87 : q11EdgeS002G001082P00AtanShifted.hi = N3.frac (30604895276835064434919046150189865376170404029992064208344768782510647360777819013320796722202655723584618710665602934327020166543582224989628929982481) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G001082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P00AtanShifted_exact : atanS q11EdgeS002G001082P00AtanReduced = q11EdgeS002G001082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G001082P00AtanReduced q11EdgeS002G001082P00AtanRatio q11EdgeS002G001082P00AtanIndex q11EdgeS002G001082P00AtanSeries q11EdgeS002G001082P00AtanShifted
    q11EdgeS002G001082P00AtanIndex_exact q11EdgeS002G001082P00AtanRatio_exact q11EdgeS002G001082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P00AtanSeries.lo = N3.frac (30604895276415951291595483340956911267587394658210918194560706512245773701073596671770048941181487620931150648797644102328480946466930490683789567803375) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5cf4869f04363fb8
  have hBridge5 : q11EdgeS002G001082P00AtanSeries.hi = N3.frac (30604895276835064434919046150189865376170404029992064208344768782510647360777819013320796722202655723584618710665602934327020166543582224989628929982481) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2031c730d7d23411
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (30604895276415951291595483340956911267587394658210918194560706512245773701073596671770048941181487620931150648797644102328480946466930490683789567803375 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (30604895276415951291595483340956911267587394658210918194560706512245773701073596671770048941181487620931150648797644102328480946466930490683789567803375 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G001082P00AtanSeries.lo) = N3.frac (30604895276415951291595483340956911267587394658210918194560706512245773701073596671770048941181487620931150648797644102328480946466930490683789567803375) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (30604895276835064434919046150189865376170404029992064208344768782510647360777819013320796722202655723584618710665602934327020166543582224989628929982481 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (30604895276835064434919046150189865376170404029992064208344768782510647360777819013320796722202655723584618710665602934327020166543582224989628929982481 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G001082P00AtanSeries.hi) = N3.frac (30604895276835064434919046150189865376170404029992064208344768782510647360777819013320796722202655723584618710665602934327020166543582224989628929982481) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G001082P00AtanShifted.lo = N3.frac (30604895276415951291595483340956911267587394658210918194560706512245773701073596671770048941181487620931150648797644102328480946466930490683789567803375) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3f7d242124517b96
  have hBridge17 : q11EdgeS002G001082P00AtanShifted.hi = N3.frac (30604895276835064434919046150189865376170404029992064208344768782510647360777819013320796722202655723584618710665602934327020166543582224989628929982481) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a80b03fe0ddc9b87
  have hInt18 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (30604895276415951291595483340956911267587394658210918194560706512245773701073596671770048941181487620931150648797644102328480946466930490683789567803375 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (30604895276415951291595483340956911267587394658210918194560706512245773701073596671770048941181487620931150648797644102328480946466930490683789567803375 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G001082P00AtanSeries.lo) = q11EdgeS002G001082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (30604895276835064434919046150189865376170404029992064208344768782510647360777819013320796722202655723584618710665602934327020166543582224989628929982481 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (30604895276835064434919046150189865376170404029992064208344768782510647360777819013320796722202655723584618710665602934327020166543582224989628929982481 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G001082P00AtanSeries.hi) = q11EdgeS002G001082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G001082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3cca19dd7d4313d6 : q11EdgeS002G001082P00AtanPositive.lo = N3.frac (66107560186391397917436239573536285057341992512262405464711039440728057738065157664365590967504389191663172922302942873572601586968712402008282083926128006409063696063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G001082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_71205deb13713ea9 : q11EdgeS002G001082P00AtanPositive.hi = N3.frac (66107560186431367661701554360750669692856097965884139470957633968480698235247981515377490386401426882383938002260740576729621501314798865927838091461246156419898603841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G001082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P00AtanPositive_exact : atanP q11EdgeS002G001082P00AtanMagnitude = q11EdgeS002G001082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G001082P00AtanMagnitude q11EdgeS002G001082P00AtanReduced q11EdgeS002G001082P00AtanShifted q11EdgeS002G001082P00AtanPositive
    q11EdgeS002G001082P00AtanReduced_exact q11EdgeS002G001082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P00AtanMagnitude = N3.frac (10774160749925925726831) (716669961350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt7 : (1 : Int) * 716669961350000000000 < (10774160749925925726831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10057490788575925726830 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G001082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G001082P00AtanShifted.lo = N3.frac (30604895276415951291595483340956911267587394658210918194560706512245773701073596671770048941181487620931150648797644102328480946466930490683789567803375) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3f7d242124517b96
  have hBridge24 : q11EdgeS002G001082P00AtanShifted.hi = N3.frac (30604895276835064434919046150189865376170404029992064208344768782510647360777819013320796722202655723584618710665602934327020166543582224989628929982481) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a80b03fe0ddc9b87
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (30604895276835064434919046150189865376170404029992064208344768782510647360777819013320796722202655723584618710665602934327020166543582224989628929982481 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66107560186391397917436239573536285057341992512262405464711039440728057738065157664365590967504389191663172922302942873572601586968712402008282083926128006409063696063 : Int) * 100000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082P00AtanShifted.hi) = N3.frac (66107560186391397917436239573536285057341992512262405464711039440728057738065157664365590967504389191663172922302942873572601586968712402008282083926128006409063696063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (30604895276415951291595483340956911267587394658210918194560706512245773701073596671770048941181487620931150648797644102328480946466930490683789567803375 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66107560186431367661701554360750669692856097965884139470957633968480698235247981515377490386401426882383938002260740576729621501314798865927838091461246156419898603841 : Int) * 200000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082P00AtanShifted.lo) = N3.frac (66107560186431367661701554360750669692856097965884139470957633968480698235247981515377490386401426882383938002260740576729621501314798865927838091461246156419898603841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G001082P00AtanPositive.lo = N3.frac (66107560186391397917436239573536285057341992512262405464711039440728057738065157664365590967504389191663172922302942873572601586968712402008282083926128006409063696063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3cca19dd7d4313d6
  have hBridge46 : q11EdgeS002G001082P00AtanPositive.hi = N3.frac (66107560186431367661701554360750669692856097965884139470957633968480698235247981515377490386401426882383938002260740576729621501314798865927838091461246156419898603841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_71205deb13713ea9
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (66107560186391397917436239573536285057341992512262405464711039440728057738065157664365590967504389191663172922302942873572601586968712402008282083926128006409063696063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66107560186391397917436239573536285057341992512262405464711039440728057738065157664365590967504389191663172922302942873572601586968712402008282083926128006409063696063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082P00AtanShifted.hi) = q11EdgeS002G001082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (66107560186431367661701554360750669692856097965884139470957633968480698235247981515377490386401426882383938002260740576729621501314798865927838091461246156419898603841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66107560186431367661701554360750669692856097965884139470957633968480698235247981515377490386401426882383938002260740576729621501314798865927838091461246156419898603841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082P00AtanShifted.lo) = q11EdgeS002G001082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G001082P00AtanValue_exact : atanI q11EdgeS002G001082P00AtanArgument = q11EdgeS002G001082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G001082P00AtanArgument q11EdgeS002G001082P00AtanMagnitude q11EdgeS002G001082P00AtanPositive q11EdgeS002G001082P00AtanValue
    q11EdgeS002G001082P00AtanMagnitude_exact q11EdgeS002G001082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P00AtanArgument = N3.frac (10774160749925925726831) (716669961350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt7 : (0 : Int) * 716669961350000000000 ≤ (10774160749925925726831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10774160749925925726831 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G001082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082P00AtanPositive.lo = N3.frac (66107560186391397917436239573536285057341992512262405464711039440728057738065157664365590967504389191663172922302942873572601586968712402008282083926128006409063696063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3cca19dd7d4313d6
  have hBridge10 : q11EdgeS002G001082P00AtanPositive.hi = N3.frac (66107560186431367661701554360750669692856097965884139470957633968480698235247981515377490386401426882383938002260740576729621501314798865927838091461246156419898603841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_71205deb13713ea9
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1654079670532 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (66107560186391397917436239573536285057341992512262405464711039440728057738065157664365590967504389191663172922302942873572601586968712402008282083926128006409063696063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32628205362794026298911340033691774417083562709023786070126099037665327850393489222030295361031656520176666737934600205060217802765562614366234684571384978296052645888 rfl
  have hInt13 : (66107560186391397917436239573536285057341992512262405464711039440728057738065157664365590967504389191663172922302942873572601586968712402008282083926128006409063696063 : Int) * 1099511627776 < ((1654079670532 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11315283215013433095646174721318593158680688333583596895639752601811194016836617764944451017873029680102834547179075210041486592382418889265590621028615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G001082P00AtanPositive.lo) = N3.frac (1654079670532) 1099511627776 := root129_rdn_cert (1654079670532 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1654079670534 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (66107560186431367661701554360750669692856097965884139470957633968480698235247981515377490386401426882383938002260740576729621501314798865927838091461246156419898603841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 32631915363933269811484948554959952761470943446303304370320007537813400677533817052125954850939434068394111435109944933872135967048500074871887981866226466087675887615 rfl
  have hInt17 : (66107560186431367661701554360750669692856097965884139470957633968480698235247981515377490386401426882383938002260740576729621501314798865927838091461246156419898603841 : Int) * 1099511627776 ≤ (1654079670534 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11311573213874189583072566200050414814293307596304078595445844101663121189696289934848791527965252131885389850003730481229568428099481428759937323733773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G001082P00AtanPositive.hi) = N3.frac (1654079670534) 1099511627776 := root129_rup_cert (1654079670534 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G001082P00AtanValue.lo = N3.frac (413519917633) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G001082P00AtanValue.hi = N3.frac (827039835267) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1654079670532 : Int) * 274877906944 = (413519917633 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G001082P00AtanPositive.lo) = q11EdgeS002G001082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1654079670534 : Int) * 549755813888 = (827039835267 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G001082P00AtanPositive.hi) = q11EdgeS002G001082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G001082P00 : EV := ⟨⟨((-158029627507 : Rat) / 549755813888), ((-79014813753 : Rat) / 274877906944)⟩, ⟨((1684474303431 : Rat) / 2199023255552), ((210559287929 : Rat) / 274877906944)⟩, ⟨((413519917633 : Rat) / 274877906944), ((827039835267 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G001082P00AtU_exact : edge q11EdgeS002G001082P00U q11EdgeS002G001082Y = q11EdgeS002G001082P00 := by
  refine q11Edge082_exact q11EdgeS002G001082P00U q11EdgeS002G001082Y q11EdgeS002G001082P00LogArgument q11EdgeS002G001082P00AtanArgument q11EdgeS002G001082P00LogValue q11EdgeS002G001082P00AtanValue q11EdgeS002G001082P00
    q11EdgeS002G001082P00LogArgument_exact q11EdgeS002G001082P00AtanArgument_exact q11EdgeS002G001082P00LogValue_exact q11EdgeS002G001082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P00U = N3.frac (10774160749925925726831) (5019588331019675845000) := rfl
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
  have hInt18 : (0 : Int) * 5019588331019675845000 ≤ (10774160749925925726831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10774160749925925726831 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G001082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003917666203935169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003917666203935168 rfl
  have hInt22 : (0 : Int) * 1003917666203935169 ≤ (143333992270000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143333992270000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G001082P00LogValue.lo = N3.frac (1684474303431) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G001082P00LogValue.hi = N3.frac (210559287929) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1684474303431 : Int) * (2199023255552 : Int) = (1684474303431 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P00LogValue.lo) = N3.frac (1684474303431) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (210559287929 : Int) * (274877906944 : Int) = (210559287929 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P00LogValue.hi) = N3.frac (210559287929) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G001082P00AtanValue.lo = N3.frac (413519917633) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G001082P00AtanValue.hi = N3.frac (827039835267) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1684474303431 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-514548952121 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P00LogValue.lo) - (1 : Rat)) = N3.frac (-514548952121) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11038191473209717804439636541440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10774160749925925726831 : Int) * (-514548952121 : Int) * (11038191473209717804439636541440000 : Int) = (-5543833123857592611111766344058551 : Int) * 5019588331019675845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P00LogValue.lo) - (1 : Rat))) = N3.frac (-5543833123857592611111766344058551) (11038191473209717804439636541440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2155896772111273008679616512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (143333992270000000 : Int) * (413519917633 : Int) * (2155896772111273008679616512 : Int) = (463058286542964521069609375 : Int) * 1003917666203935169 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G001082Y * q11EdgeS002G001082P00AtanValue.lo) = N3.frac (463058286542964521069609375) (2155896772111273008679616512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11038191473209717804439636541440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2155896772111273008679616512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11038191473209717804439636541440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5543833123857592611111766344058551 : Int) * 2155896772111273008679616512 + (463058286542964521069609375 : Int) * 11038191473209717804439636541440000) * (11038191473209717804439636541440000 : Int) = (-3172974696757614263235366344058551 : Int) * 11038191473209717804439636541440000 * 2155896772111273008679616512 := rfl
  have hBridge57 : ((q11EdgeS002G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P00AtanValue.lo)) = N3.frac (-3172974696757614263235366344058551) (11038191473209717804439636541440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((210559287929 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-64318619015 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P00LogValue.hi) - (1 : Rat)) = N3.frac (-64318619015) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (275954786830242945110990913536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10774160749925925726831 : Int) * (-64318619015 : Int) * (275954786830242945110990913536000 : Int) = (-138595828096170461259046010458293 : Int) * 5019588331019675845000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P00LogValue.hi) - (1 : Rat))) = N3.frac (-138595828096170461259046010458293) (275954786830242945110990913536000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4311793544222546017359233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (143333992270000000 : Int) * (827039835267 : Int) * (4311793544222546017359233024 : Int) = (926116573087048838953828125 : Int) * 1003917666203935169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G001082Y * q11EdgeS002G001082P00AtanValue.hi) = N3.frac (926116573087048838953828125) (4311793544222546017359233024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (275954786830242945110990913536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4311793544222546017359233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (275954786830242945110990913536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-138595828096170461259046010458293 : Int) * 4311793544222546017359233024 + (926116573087048838953828125 : Int) * 275954786830242945110990913536000) * (275954786830242945110990913536000 : Int) = (-79324367418599335566001010458293 : Int) * 275954786830242945110990913536000 * 4311793544222546017359233024 := rfl
  have hBridge77 : ((q11EdgeS002G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P00AtanValue.hi)) = N3.frac (-79324367418599335566001010458293) (275954786830242945110990913536000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11038191473209717804439636541440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-316059255014 : Int) * 11038191473209717804439636541440000 ≤ (-3172974696757614263235366344058551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 526100764130665852954462518247424 rfl
  have hInt80 : (-3172974696757614263235366344058551 : Int) * 1099511627776 < ((-316059255014 : Int)+1) * 11038191473209717804439636541440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10512090709079051951485174023192575 rfl
  have hBridge81 : (rdn ((q11EdgeS002G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P00AtanValue.lo))) = N3.frac (-316059255014) 1099511627776 := root129_rdn_cert (-316059255014 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (275954786830242945110990913536000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-316059255012 : Int)-1) * 275954786830242945110990913536000 < (-79324367418599335566001010458293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112154303453017438541921367621631 rfl
  have hInt84 : (-79324367418599335566001010458293 : Int) * 1099511627776 ≤ (-316059255012 : Int) * 275954786830242945110990913536000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 163800483377225506569069545914368 rfl
  have hBridge85 : (rup ((q11EdgeS002G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P00AtanValue.hi))) = N3.frac (-316059255012) 1099511627776 := root129_rup_cert (-316059255012 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G001082P00.g.lo = N3.frac (-158029627507) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-316059255014 : Int) * 549755813888 = (-158029627507 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P00AtanValue.lo))) = q11EdgeS002G001082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G001082P00.g.hi = N3.frac (-79014813753) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-316059255012 : Int) * 274877906944 = (-79014813753 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P00AtanValue.hi))) = q11EdgeS002G001082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G001082P00.l.lo = N3.frac (1684474303431) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1684474303431 : Int) * 2199023255552 = (1684474303431 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P00LogValue.lo) = q11EdgeS002G001082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G001082P00.l.hi = N3.frac (210559287929) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (210559287929 : Int) * 274877906944 = (210559287929 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P00LogValue.hi) = q11EdgeS002G001082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G001082P00.a.lo = N3.frac (413519917633) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (413519917633 : Int) * 274877906944 = (413519917633 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G001082P00AtanValue.lo = q11EdgeS002G001082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G001082P00.a.hi = N3.frac (827039835267) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (827039835267 : Int) * 549755813888 = (827039835267 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G001082P00AtanValue.hi = q11EdgeS002G001082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G001082P00_exact : edge (q11EdgeS002G001082X - pinnedEdge 0) q11EdgeS002G001082Y = q11EdgeS002G001082P00 := by
  rw [q11EdgeS002G001082P00U_exact]
  exact q11EdgeS002G001082P00AtU_exact

end Li2Lean.P0.Q11Data
end
