/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G000.Coordinates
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
def q11EdgeS003G000082P02U : Rat := ((9504071411412782009549 : Rat) / 5042953842797936005000)
def q11EdgeS003G000082P02LogArgument : Rat := ((91453644628317031332132448794685310727183401 : Rat) / 25431383460590469848806464288075360025000000)
def q11EdgeS003G000082P02AtanArgument : Rat := ((9504071411412782009549 : Rat) / 1061259268550000000000)
theorem q11EdgeS003G000082P02U_exact : q11EdgeS003G000082X - pinnedEdge 2 = q11EdgeS003G000082P02U := by
  have hBridge1 : q11EdgeS003G000082X = N3.frac (12025548332811750012049) (5042953842797936005000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025548332811750012049 : Int) * 32 - (16 : Int) * 5042953842797936005000) * (5042953842797936005000 : Int) = (9504071411412782009549 : Int) * 5042953842797936005000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G000082X - pinnedEdge 2) = N3.frac (9504071411412782009549) (5042953842797936005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G000082P02U = N3.frac (9504071411412782009549) (5042953842797936005000) := rfl
  have hInt9 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9504071411412782009549 : Int) * 5042953842797936005000 = (9504071411412782009549 : Int) * 5042953842797936005000 := rfl
  have hBridge12 : (q11EdgeS003G000082X - pinnedEdge 2) = q11EdgeS003G000082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G000082P02LogArgument_exact : q11EdgeS003G000082P02U ^ 2 + q11EdgeS003G000082Y ^ 2 = q11EdgeS003G000082P02LogArgument := by
  have hBridge1 : q11EdgeS003G000082P02U = N3.frac (9504071411412782009549) (5042953842797936005000) := rfl
  have hInt2 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9504071411412782009549 : Int) * (9504071411412782009549 : Int) * (25431383460590469848806464288075360025000000 : Int) = (90327373393233750313029948794685310727183401 : Int) * 5042953842797936005000 * 5042953842797936005000 := rfl
  have hBridge6 : (q11EdgeS003G000082P02U * q11EdgeS003G000082P02U) = N3.frac (90327373393233750313029948794685310727183401) (25431383460590469848806464288075360025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P02U ^ 2) = (q11EdgeS003G000082P02U * q11EdgeS003G000082P02U) := pow_two q11EdgeS003G000082P02U
  have hBridge8 : (q11EdgeS003G000082P02U ^ 2) = N3.frac (90327373393233750313029948794685310727183401) (25431383460590469848806464288075360025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082Y = N3.frac (212251853710000000) (1008590768559587201) := rfl
  have hInt10 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017255338423618793952258571523014401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (212251853710000000 : Int) * (212251853710000000 : Int) * (1017255338423618793952258571523014401 : Int) = (45050849403331240764100000000000000 : Int) * 1008590768559587201 * 1008590768559587201 := rfl
  have hBridge14 : (q11EdgeS003G000082Y * q11EdgeS003G000082Y) = N3.frac (45050849403331240764100000000000000) (1017255338423618793952258571523014401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G000082Y ^ 2) = (q11EdgeS003G000082Y * q11EdgeS003G000082Y) := pow_two q11EdgeS003G000082Y
  have hBridge16 : (q11EdgeS003G000082Y ^ 2) = N3.frac (45050849403331240764100000000000000) (1017255338423618793952258571523014401) := hBridge15.trans hBridge14
  have hInt17 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017255338423618793952258571523014401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((90327373393233750313029948794685310727183401 : Int) * 1017255338423618793952258571523014401 + (45050849403331240764100000000000000 : Int) * 25431383460590469848806464288075360025000000) * (25431383460590469848806464288075360025000000 : Int) = (91453644628317031332132448794685310727183401 : Int) * 25431383460590469848806464288075360025000000 * 1017255338423618793952258571523014401 := rfl
  have hBridge21 : ((q11EdgeS003G000082P02U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = N3.frac (91453644628317031332132448794685310727183401) (25431383460590469848806464288075360025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G000082P02LogArgument = N3.frac (91453644628317031332132448794685310727183401) (25431383460590469848806464288075360025000000) := rfl
  have hInt23 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91453644628317031332132448794685310727183401 : Int) * 25431383460590469848806464288075360025000000 = (91453644628317031332132448794685310727183401 : Int) * 25431383460590469848806464288075360025000000 := rfl
  have hBridge26 : ((q11EdgeS003G000082P02U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = q11EdgeS003G000082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G000082P02AtanArgument_exact : q11EdgeS003G000082P02U / q11EdgeS003G000082Y = q11EdgeS003G000082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G000082P02U = N3.frac (9504071411412782009549) (5042953842797936005000) := rfl
  have hBridge2 : q11EdgeS003G000082Y = N3.frac (212251853710000000) (1008590768559587201) := rfl
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212251853710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9504071411412782009549 : Int) * 1008590768559587201 * (1061259268550000000000 : Int) = (9504071411412782009549 : Int) * 5042953842797936005000 * (212251853710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G000082P02U / q11EdgeS003G000082Y) = N3.frac (9504071411412782009549) (1061259268550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G000082P02AtanArgument = N3.frac (9504071411412782009549) (1061259268550000000000) := rfl
  have hInt10 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9504071411412782009549 : Int) * 1061259268550000000000 = (9504071411412782009549 : Int) * 1061259268550000000000 := rfl
  have hBridge13 : (q11EdgeS003G000082P02U / q11EdgeS003G000082Y) = q11EdgeS003G000082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G000082P02LogK : Int := 2
def q11EdgeS003G000082P02LogDown : Rat := ((988486782749 : Rat) / 1099511627776)
def q11EdgeS003G000082P02LogUp : Rat := ((494243391375 : Rat) / 549755813888)
def q11EdgeS003G000082P02LogY : Rat := ((-111024845027 : Rat) / 2087998410525)
theorem q11EdgeS003G000082P02LogK_exact : logRed q11EdgeS003G000082P02LogArgument = q11EdgeS003G000082P02LogK := by
  have hBridge1 : q11EdgeS003G000082P02LogArgument = N3.frac (91453644628317031332132448794685310727183401) (25431383460590469848806464288075360025000000) := rfl
  have hInt2 : (25431383460590469848806464288075360025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1165936307715214699775916940453388379376601 : Int) * 91453644628317031332132448794685310727183401 + (-4192816521770286986391184536746040487824999 : Int) * 25431383460590469848806464288075360025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G000082P02LogArgument.num = (91453644628317031332132448794685310727183401 : Int) ∧ q11EdgeS003G000082P02LogArgument.den = (25431383460590469848806464288075360025000000 : Nat) := N3.canonical hInt2 (1165936307715214699775916940453388379376601) (-4192816521770286986391184536746040487824999) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 91453644628317031332132448794685310727183401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91453644628317031332132448794685310727183401 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91453644628317031332132448794685310727183401 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25431383460590469848806464288075360025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25431383460590469848806464288075360025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25431383460590469848806464288075360025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101725533842361879395225857152301440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91453644628317031332132448794685310727183401 : Int) * 1 * (101725533842361879395225857152301440100000000 : Int) = (91453644628317031332132448794685310727183401 : Int) * 25431383460590469848806464288075360025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G000082P02LogArgument / pow2z (2 : Int)) = N3.frac (91453644628317031332132448794685310727183401) (101725533842361879395225857152301440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (101725533842361879395225857152301440100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101725533842361879395225857152301440099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (91453644628317031332132448794685310727183401 : Int) * 3 ≤ (4 : Int) * 101725533842361879395225857152301440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132541201484496423584506082225149828218449797 rfl
  have hBridge42 : (q11EdgeS003G000082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101725533842361879395225857152301440100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101725533842361879395225857152301440099999999 rfl
  have hInt45 : (2 : Int) * 101725533842361879395225857152301440100000000 ≤ (91453644628317031332132448794685310727183401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70909866200227335205945632079453051981550203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G000082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G000082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G000082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91453644628317031332132448794685310727183401 : Int) - (Nat.log2 25431383460590469848806464288075360025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G000082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G000082P02LogDown_exact : rdn (q11EdgeS003G000082P02LogArgument / pow2z q11EdgeS003G000082P02LogK) = q11EdgeS003G000082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G000082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G000082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G000082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P02LogArgument = N3.frac (91453644628317031332132448794685310727183401) (25431383460590469848806464288075360025000000) := rfl
  have hInt10 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101725533842361879395225857152301440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91453644628317031332132448794685310727183401 : Int) * 1 * (101725533842361879395225857152301440100000000 : Int) = (91453644628317031332132448794685310727183401 : Int) * 25431383460590469848806464288075360025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P02LogArgument / pow2z q11EdgeS003G000082P02LogK) = N3.frac (91453644628317031332132448794685310727183401) (101725533842361879395225857152301440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101725533842361879395225857152301440100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (988486782749 : Int) * 101725533842361879395225857152301440100000000 ≤ (91453644628317031332132448794685310727183401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67883332588981100779113789833238650297746176 rfl
  have hInt18 : (91453644628317031332132448794685310727183401 : Int) * 1099511627776 < ((988486782749 : Int)+1) * 101725533842361879395225857152301440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33842201253380778616112067319062789802253823 rfl
  have hBridge19 : (rdn (q11EdgeS003G000082P02LogArgument / pow2z q11EdgeS003G000082P02LogK)) = N3.frac (988486782749) 1099511627776 := root129_rdn_cert (988486782749 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G000082P02LogDown = N3.frac (988486782749) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (988486782749 : Int) * 1099511627776 = (988486782749 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G000082P02LogArgument / pow2z q11EdgeS003G000082P02LogK)) = q11EdgeS003G000082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G000082P02LogUp_exact : rup (q11EdgeS003G000082P02LogArgument / pow2z q11EdgeS003G000082P02LogK) = q11EdgeS003G000082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G000082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G000082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G000082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P02LogArgument = N3.frac (91453644628317031332132448794685310727183401) (25431383460590469848806464288075360025000000) := rfl
  have hInt10 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101725533842361879395225857152301440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91453644628317031332132448794685310727183401 : Int) * 1 * (101725533842361879395225857152301440100000000 : Int) = (91453644628317031332132448794685310727183401 : Int) * 25431383460590469848806464288075360025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P02LogArgument / pow2z q11EdgeS003G000082P02LogK) = N3.frac (91453644628317031332132448794685310727183401) (101725533842361879395225857152301440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101725533842361879395225857152301440100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((988486782750 : Int)-1) * 101725533842361879395225857152301440100000000 < (91453644628317031332132448794685310727183401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67883332588981100779113789833238650297746175 rfl
  have hInt18 : (91453644628317031332132448794685310727183401 : Int) * 1099511627776 ≤ (988486782750 : Int) * 101725533842361879395225857152301440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33842201253380778616112067319062789802253824 rfl
  have hBridge19 : (rup (q11EdgeS003G000082P02LogArgument / pow2z q11EdgeS003G000082P02LogK)) = N3.frac (988486782750) 1099511627776 := root129_rup_cert (988486782750 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G000082P02LogUp = N3.frac (494243391375) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (988486782750 : Int) * 549755813888 = (494243391375 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G000082P02LogArgument / pow2z q11EdgeS003G000082P02LogK)) = q11EdgeS003G000082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G000082P02LogY_exact : logCoordinate q11EdgeS003G000082P02LogDown = q11EdgeS003G000082P02LogY := by
  have hBridge1 : q11EdgeS003G000082P02LogDown = N3.frac (988486782749) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((988486782749 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-111024845027 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G000082P02LogDown - (1 : Rat)) = N3.frac (-111024845027) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((988486782749 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2087998410525 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G000082P02LogDown + (1 : Rat)) = N3.frac (2087998410525) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-111024845027 : Int) * 1099511627776 * (2087998410525 : Int) = (-111024845027 : Int) * 1099511627776 * (2087998410525 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G000082P02LogDown - (1 : Rat)) / (q11EdgeS003G000082P02LogDown + (1 : Rat))) = N3.frac (-111024845027) (2087998410525) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G000082P02LogDown = ((q11EdgeS003G000082P02LogDown - (1 : Rat)) / (q11EdgeS003G000082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G000082P02LogDown = N3.frac (-111024845027) (2087998410525) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G000082P02LogY = N3.frac (-111024845027) (2087998410525) := rfl
  have hInt23 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-111024845027 : Int) * 2087998410525 = (-111024845027 : Int) * 2087998410525 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G000082P02LogDown = q11EdgeS003G000082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G000082P02LogH0 : Rat := ((40465127330969495981572290606816971475982163645279222082865967839964825143995275662473006082884997238128287771148610120073556 : Rat) / 40426962136160561277808934781517464489277352751906234586032428336714795996456352212590363512270391935651174846553802490234375)
def q11EdgeS003G000082P02LogH1 : Rat := ((3096186639323953355855857539015735329187548693199437983744429747022434344852029516670556375119586789 : Rat) / 9272797596762527256908008622482813896359437555381749367252152376959688355307648250795959320068359375)
def q11EdgeS003G000082P02LogH2 : Rat := ((426244283370317712550031639770563349364803293658898377464283301363109498016 : Rat) / 2126916560807184777710732877285539387573999872054936584585058617197021484375)
def q11EdgeS003G000082P02LogH3 : Rat := ((69847083635352740382588962806337794469104093790029 : Rat) / 487854286630312937877941647301017696145236749609375)
def q11EdgeS003G000082P02LogH4 : Rat := ((1780298134511985742155868 : Rat) / 15985703661968063579510625)
def q11EdgeS003G000082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082P02LogP1 : Rat := ((12326516213269366630729 : Rat) / 4359737362354926430775625)
def q11EdgeS003G000082P02LogP2 : Rat := ((151943001955992565650916963400304293447071441 : Rat) / 19007309868713491086153570674065624525139094140625)
def q11EdgeS003G000082P02LogP3 : Rat := ((1872927877103361447503230421810938321509327549674963480354328910489 : Rat) / 82866878992487718612106475738397638476909085924218308490326959111572265625)
def q11EdgeS003G000082P02LogP4 : Rat := ((23086675843398760631301469221521577628894278602098998332772944591666449419865299357816481 : Rat) / 361277828445293269749662673603226515442575489170717507815018923777650195661336944836206207275390625)
def q11EdgeS003G000082P02LogP5 : Rat := ((284578284094149052032512594237074260950372184352380151324778117965131989886539450981842753694144445877277244649 : Rat) / 1575076446863398491343205251227953161919896860463879269585679026105771272589208527763260916062482802687708110904693603515625)
def q11EdgeS003G000082P02LogP6 : Rat := ((3507858832830904201882428197958313470163655314734608329221831595958956689471153882609315906927753588788434072024076860248321774219121 : Rat) / 6866919633955602374487384891911356978231874098701997212936727925755453375267449391298436389298527147803040995376938192929585437741339206695556640625)
theorem q11EdgeS003G000082P02LogH6_exact : hsum (q11EdgeS003G000082P02LogY ^ 2) 6 0 = q11EdgeS003G000082P02LogH6 := by
  have hBridge1 : q11EdgeS003G000082P02LogY = N3.frac (-111024845027) (2087998410525) := rfl
  have hInt2 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111024845027 : Int) * (-111024845027 : Int) * (4359737362354926430775625 : Int) = (12326516213269366630729 : Int) * 2087998410525 * 2087998410525 := rfl
  have hBridge6 : (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogY) = N3.frac (12326516213269366630729) (4359737362354926430775625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P02LogY ^ 2) = (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogY) := pow_two q11EdgeS003G000082P02LogY
  have hBridge8 : (q11EdgeS003G000082P02LogY ^ 2) = N3.frac (12326516213269366630729) (4359737362354926430775625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G000082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G000082P02LogH5_exact : hsum (q11EdgeS003G000082P02LogY ^ 2) 5 1 = q11EdgeS003G000082P02LogH5 := by
  have hBridge1 : q11EdgeS003G000082P02LogY = N3.frac (-111024845027) (2087998410525) := rfl
  have hInt2 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111024845027 : Int) * (-111024845027 : Int) * (4359737362354926430775625 : Int) = (12326516213269366630729 : Int) * 2087998410525 * 2087998410525 := rfl
  have hBridge6 : (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogY) = N3.frac (12326516213269366630729) (4359737362354926430775625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P02LogY ^ 2) = (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogY) := pow_two q11EdgeS003G000082P02LogY
  have hBridge8 : (q11EdgeS003G000082P02LogY ^ 2) = N3.frac (12326516213269366630729) (4359737362354926430775625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12326516213269366630729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4359737362354926430775625 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G000082P02LogY ^ 2) * q11EdgeS003G000082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082P02LogY ^ 2) * q11EdgeS003G000082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082P02LogY ^ 2) * q11EdgeS003G000082P02LogH6)) = q11EdgeS003G000082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P02LogY ^ 2) 5 0 q11EdgeS003G000082P02LogH6 q11EdgeS003G000082P02LogH5 q11EdgeS003G000082P02LogH6_exact hBridge32
theorem q11EdgeS003G000082P02LogH4_exact : hsum (q11EdgeS003G000082P02LogY ^ 2) 4 2 = q11EdgeS003G000082P02LogH4 := by
  have hBridge1 : q11EdgeS003G000082P02LogY = N3.frac (-111024845027) (2087998410525) := rfl
  have hInt2 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111024845027 : Int) * (-111024845027 : Int) * (4359737362354926430775625 : Int) = (12326516213269366630729 : Int) * 2087998410525 * 2087998410525 := rfl
  have hBridge6 : (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogY) = N3.frac (12326516213269366630729) (4359737362354926430775625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P02LogY ^ 2) = (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogY) := pow_two q11EdgeS003G000082P02LogY
  have hBridge8 : (q11EdgeS003G000082P02LogY ^ 2) = N3.frac (12326516213269366630729) (4359737362354926430775625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P02LogH4 = N3.frac (1780298134511985742155868) (15985703661968063579510625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47957110985904190738531875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12326516213269366630729 : Int) * (1 : Int) * (47957110985904190738531875 : Int) = (12326516213269366630729 : Int) * 4359737362354926430775625 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G000082P02LogY ^ 2) * q11EdgeS003G000082P02LogH5) = N3.frac (12326516213269366630729) (47957110985904190738531875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47957110985904190738531875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15985703661968063579510625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47957110985904190738531875 + (12326516213269366630729 : Int) * 9) * (15985703661968063579510625 : Int) = (1780298134511985742155868 : Int) * 9 * 47957110985904190738531875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082P02LogY ^ 2) * q11EdgeS003G000082P02LogH5)) = N3.frac (1780298134511985742155868) (15985703661968063579510625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15985703661968063579510625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15985703661968063579510625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1780298134511985742155868 : Int) * 15985703661968063579510625 = (1780298134511985742155868 : Int) * 15985703661968063579510625 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082P02LogY ^ 2) * q11EdgeS003G000082P02LogH5)) = q11EdgeS003G000082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P02LogY ^ 2) 4 1 q11EdgeS003G000082P02LogH5 q11EdgeS003G000082P02LogH4 q11EdgeS003G000082P02LogH5_exact hBridge32
theorem q11EdgeS003G000082P02LogH3_exact : hsum (q11EdgeS003G000082P02LogY ^ 2) 3 3 = q11EdgeS003G000082P02LogH3 := by
  have hBridge1 : q11EdgeS003G000082P02LogY = N3.frac (-111024845027) (2087998410525) := rfl
  have hInt2 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111024845027 : Int) * (-111024845027 : Int) * (4359737362354926430775625 : Int) = (12326516213269366630729 : Int) * 2087998410525 * 2087998410525 := rfl
  have hBridge6 : (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogY) = N3.frac (12326516213269366630729) (4359737362354926430775625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P02LogY ^ 2) = (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogY) := pow_two q11EdgeS003G000082P02LogY
  have hBridge8 : (q11EdgeS003G000082P02LogY ^ 2) = N3.frac (12326516213269366630729) (4359737362354926430775625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P02LogH3 = N3.frac (69847083635352740382588962806337794469104093790029) (487854286630312937877941647301017696145236749609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P02LogH4 = N3.frac (1780298134511985742155868) (15985703661968063579510625) := rfl
  have hInt19 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15985703661968063579510625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69693469518616133982563092471573956592176678515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12326516213269366630729 : Int) * (1780298134511985742155868 : Int) * (69693469518616133982563092471573956592176678515625 : Int) = (21944873819515200003695762109119696703916467772 : Int) * 4359737362354926430775625 * 15985703661968063579510625 := rfl
  have hBridge23 : ((q11EdgeS003G000082P02LogY ^ 2) * q11EdgeS003G000082P02LogH4) = N3.frac (21944873819515200003695762109119696703916467772) (69693469518616133982563092471573956592176678515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69693469518616133982563092471573956592176678515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (487854286630312937877941647301017696145236749609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69693469518616133982563092471573956592176678515625 + (21944873819515200003695762109119696703916467772 : Int) * 7) * (487854286630312937877941647301017696145236749609375 : Int) = (69847083635352740382588962806337794469104093790029 : Int) * 7 * 69693469518616133982563092471573956592176678515625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082P02LogY ^ 2) * q11EdgeS003G000082P02LogH4)) = N3.frac (69847083635352740382588962806337794469104093790029) (487854286630312937877941647301017696145236749609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (487854286630312937877941647301017696145236749609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (487854286630312937877941647301017696145236749609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69847083635352740382588962806337794469104093790029 : Int) * 487854286630312937877941647301017696145236749609375 = (69847083635352740382588962806337794469104093790029 : Int) * 487854286630312937877941647301017696145236749609375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082P02LogY ^ 2) * q11EdgeS003G000082P02LogH4)) = q11EdgeS003G000082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P02LogY ^ 2) 3 2 q11EdgeS003G000082P02LogH4 q11EdgeS003G000082P02LogH3 q11EdgeS003G000082P02LogH4_exact hBridge32
theorem q11EdgeS003G000082P02LogH2_exact : hsum (q11EdgeS003G000082P02LogY ^ 2) 2 4 = q11EdgeS003G000082P02LogH2 := by
  have hBridge1 : q11EdgeS003G000082P02LogY = N3.frac (-111024845027) (2087998410525) := rfl
  have hInt2 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111024845027 : Int) * (-111024845027 : Int) * (4359737362354926430775625 : Int) = (12326516213269366630729 : Int) * 2087998410525 * 2087998410525 := rfl
  have hBridge6 : (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogY) = N3.frac (12326516213269366630729) (4359737362354926430775625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P02LogY ^ 2) = (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogY) := pow_two q11EdgeS003G000082P02LogY
  have hBridge8 : (q11EdgeS003G000082P02LogY ^ 2) = N3.frac (12326516213269366630729) (4359737362354926430775625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P02LogH2 = N3.frac (426244283370317712550031639770563349364803293658898377464283301363109498016) (2126916560807184777710732877285539387573999872054936584585058617197021484375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P02LogH3 = N3.frac (69847083635352740382588962806337794469104093790029) (487854286630312937877941647301017696145236749609375) := rfl
  have hInt19 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (487854286630312937877941647301017696145236749609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2126916560807184777710732877285539387573999872054936584585058617197021484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12326516213269366630729 : Int) * (69847083635352740382588962806337794469104093790029 : Int) * (2126916560807184777710732877285539387573999872054936584585058617197021484375 : Int) = (860971208880757007885064313455471850003319247911060547271577923705201141 : Int) * 4359737362354926430775625 * 487854286630312937877941647301017696145236749609375 := rfl
  have hBridge23 : ((q11EdgeS003G000082P02LogY ^ 2) * q11EdgeS003G000082P02LogH3) = N3.frac (860971208880757007885064313455471850003319247911060547271577923705201141) (2126916560807184777710732877285539387573999872054936584585058617197021484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2126916560807184777710732877285539387573999872054936584585058617197021484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2126916560807184777710732877285539387573999872054936584585058617197021484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2126916560807184777710732877285539387573999872054936584585058617197021484375 + (860971208880757007885064313455471850003319247911060547271577923705201141 : Int) * 5) * (2126916560807184777710732877285539387573999872054936584585058617197021484375 : Int) = (426244283370317712550031639770563349364803293658898377464283301363109498016 : Int) * 5 * 2126916560807184777710732877285539387573999872054936584585058617197021484375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082P02LogY ^ 2) * q11EdgeS003G000082P02LogH3)) = N3.frac (426244283370317712550031639770563349364803293658898377464283301363109498016) (2126916560807184777710732877285539387573999872054936584585058617197021484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2126916560807184777710732877285539387573999872054936584585058617197021484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2126916560807184777710732877285539387573999872054936584585058617197021484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (426244283370317712550031639770563349364803293658898377464283301363109498016 : Int) * 2126916560807184777710732877285539387573999872054936584585058617197021484375 = (426244283370317712550031639770563349364803293658898377464283301363109498016 : Int) * 2126916560807184777710732877285539387573999872054936584585058617197021484375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082P02LogY ^ 2) * q11EdgeS003G000082P02LogH3)) = q11EdgeS003G000082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P02LogY ^ 2) 2 3 q11EdgeS003G000082P02LogH3 q11EdgeS003G000082P02LogH2 q11EdgeS003G000082P02LogH3_exact hBridge32
theorem q11EdgeS003G000082P02LogH1_exact : hsum (q11EdgeS003G000082P02LogY ^ 2) 1 5 = q11EdgeS003G000082P02LogH1 := by
  have hBridge1 : q11EdgeS003G000082P02LogY = N3.frac (-111024845027) (2087998410525) := rfl
  have hInt2 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111024845027 : Int) * (-111024845027 : Int) * (4359737362354926430775625 : Int) = (12326516213269366630729 : Int) * 2087998410525 * 2087998410525 := rfl
  have hBridge6 : (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogY) = N3.frac (12326516213269366630729) (4359737362354926430775625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P02LogY ^ 2) = (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogY) := pow_two q11EdgeS003G000082P02LogY
  have hBridge8 : (q11EdgeS003G000082P02LogY ^ 2) = N3.frac (12326516213269366630729) (4359737362354926430775625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P02LogH1 = N3.frac (3096186639323953355855857539015735329187548693199437983744429747022434344852029516670556375119586789) (9272797596762527256908008622482813896359437555381749367252152376959688355307648250795959320068359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P02LogH2 = N3.frac (426244283370317712550031639770563349364803293658898377464283301363109498016) (2126916560807184777710732877285539387573999872054936584585058617197021484375) := rfl
  have hInt19 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2126916560807184777710732877285539387573999872054936584585058617197021484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9272797596762527256908008622482813896359437555381749367252152376959688355307648250795959320068359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12326516213269366630729 : Int) * (426244283370317712550031639770563349364803293658898377464283301363109498016 : Int) * (9272797596762527256908008622482813896359437555381749367252152376959688355307648250795959320068359375 : Int) = (5254107069777603553187998188130697067736174738854861327045621369204893082813433071903268430133664 : Int) * 4359737362354926430775625 * 2126916560807184777710732877285539387573999872054936584585058617197021484375 := rfl
  have hBridge23 : ((q11EdgeS003G000082P02LogY ^ 2) * q11EdgeS003G000082P02LogH2) = N3.frac (5254107069777603553187998188130697067736174738854861327045621369204893082813433071903268430133664) (9272797596762527256908008622482813896359437555381749367252152376959688355307648250795959320068359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9272797596762527256908008622482813896359437555381749367252152376959688355307648250795959320068359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9272797596762527256908008622482813896359437555381749367252152376959688355307648250795959320068359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9272797596762527256908008622482813896359437555381749367252152376959688355307648250795959320068359375 + (5254107069777603553187998188130697067736174738854861327045621369204893082813433071903268430133664 : Int) * 3) * (9272797596762527256908008622482813896359437555381749367252152376959688355307648250795959320068359375 : Int) = (3096186639323953355855857539015735329187548693199437983744429747022434344852029516670556375119586789 : Int) * 3 * 9272797596762527256908008622482813896359437555381749367252152376959688355307648250795959320068359375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082P02LogY ^ 2) * q11EdgeS003G000082P02LogH2)) = N3.frac (3096186639323953355855857539015735329187548693199437983744429747022434344852029516670556375119586789) (9272797596762527256908008622482813896359437555381749367252152376959688355307648250795959320068359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9272797596762527256908008622482813896359437555381749367252152376959688355307648250795959320068359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9272797596762527256908008622482813896359437555381749367252152376959688355307648250795959320068359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3096186639323953355855857539015735329187548693199437983744429747022434344852029516670556375119586789 : Int) * 9272797596762527256908008622482813896359437555381749367252152376959688355307648250795959320068359375 = (3096186639323953355855857539015735329187548693199437983744429747022434344852029516670556375119586789 : Int) * 9272797596762527256908008622482813896359437555381749367252152376959688355307648250795959320068359375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082P02LogY ^ 2) * q11EdgeS003G000082P02LogH2)) = q11EdgeS003G000082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P02LogY ^ 2) 1 4 q11EdgeS003G000082P02LogH2 q11EdgeS003G000082P02LogH1 q11EdgeS003G000082P02LogH2_exact hBridge32
theorem q11EdgeS003G000082P02LogH0_exact : hsum (q11EdgeS003G000082P02LogY ^ 2) 0 6 = q11EdgeS003G000082P02LogH0 := by
  have hBridge1 : q11EdgeS003G000082P02LogY = N3.frac (-111024845027) (2087998410525) := rfl
  have hInt2 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111024845027 : Int) * (-111024845027 : Int) * (4359737362354926430775625 : Int) = (12326516213269366630729 : Int) * 2087998410525 * 2087998410525 := rfl
  have hBridge6 : (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogY) = N3.frac (12326516213269366630729) (4359737362354926430775625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P02LogY ^ 2) = (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogY) := pow_two q11EdgeS003G000082P02LogY
  have hBridge8 : (q11EdgeS003G000082P02LogY ^ 2) = N3.frac (12326516213269366630729) (4359737362354926430775625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P02LogH0 = N3.frac (40465127330969495981572290606816971475982163645279222082865967839964825143995275662473006082884997238128287771148610120073556) (40426962136160561277808934781517464489277352751906234586032428336714795996456352212590363512270391935651174846553802490234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P02LogH1 = N3.frac (3096186639323953355855857539015735329187548693199437983744429747022434344852029516670556375119586789) (9272797596762527256908008622482813896359437555381749367252152376959688355307648250795959320068359375) := rfl
  have hInt19 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9272797596762527256908008622482813896359437555381749367252152376959688355307648250795959320068359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40426962136160561277808934781517464489277352751906234586032428336714795996456352212590363512270391935651174846553802490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12326516213269366630729 : Int) * (3096186639323953355855857539015735329187548693199437983744429747022434344852029516670556375119586789 : Int) * (40426962136160561277808934781517464489277352751906234586032428336714795996456352212590363512270391935651174846553802490234375 : Int) = (38165194808934703763355825299506986704810893372987496833539503250029147538923449882642570614605302477112924594807629839181 : Int) * 4359737362354926430775625 * 9272797596762527256908008622482813896359437555381749367252152376959688355307648250795959320068359375 := rfl
  have hBridge23 : ((q11EdgeS003G000082P02LogY ^ 2) * q11EdgeS003G000082P02LogH1) = N3.frac (38165194808934703763355825299506986704810893372987496833539503250029147538923449882642570614605302477112924594807629839181) (40426962136160561277808934781517464489277352751906234586032428336714795996456352212590363512270391935651174846553802490234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40426962136160561277808934781517464489277352751906234586032428336714795996456352212590363512270391935651174846553802490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40426962136160561277808934781517464489277352751906234586032428336714795996456352212590363512270391935651174846553802490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40426962136160561277808934781517464489277352751906234586032428336714795996456352212590363512270391935651174846553802490234375 + (38165194808934703763355825299506986704810893372987496833539503250029147538923449882642570614605302477112924594807629839181 : Int) * 1) * (40426962136160561277808934781517464489277352751906234586032428336714795996456352212590363512270391935651174846553802490234375 : Int) = (40465127330969495981572290606816971475982163645279222082865967839964825143995275662473006082884997238128287771148610120073556 : Int) * 1 * 40426962136160561277808934781517464489277352751906234586032428336714795996456352212590363512270391935651174846553802490234375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082P02LogY ^ 2) * q11EdgeS003G000082P02LogH1)) = N3.frac (40465127330969495981572290606816971475982163645279222082865967839964825143995275662473006082884997238128287771148610120073556) (40426962136160561277808934781517464489277352751906234586032428336714795996456352212590363512270391935651174846553802490234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40426962136160561277808934781517464489277352751906234586032428336714795996456352212590363512270391935651174846553802490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40426962136160561277808934781517464489277352751906234586032428336714795996456352212590363512270391935651174846553802490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40465127330969495981572290606816971475982163645279222082865967839964825143995275662473006082884997238128287771148610120073556 : Int) * 40426962136160561277808934781517464489277352751906234586032428336714795996456352212590363512270391935651174846553802490234375 = (40465127330969495981572290606816971475982163645279222082865967839964825143995275662473006082884997238128287771148610120073556 : Int) * 40426962136160561277808934781517464489277352751906234586032428336714795996456352212590363512270391935651174846553802490234375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082P02LogY ^ 2) * q11EdgeS003G000082P02LogH1)) = q11EdgeS003G000082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P02LogY ^ 2) 0 5 q11EdgeS003G000082P02LogH1 q11EdgeS003G000082P02LogH0 q11EdgeS003G000082P02LogH1_exact hBridge32
theorem q11EdgeS003G000082P02LogP0_exact : (q11EdgeS003G000082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G000082P02LogP0 := by
  have hBridge1 : q11EdgeS003G000082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G000082P02LogP1_exact : (q11EdgeS003G000082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G000082P02LogP1 := by
  have hBridge1 : q11EdgeS003G000082P02LogP1 = N3.frac (12326516213269366630729) (4359737362354926430775625) := rfl
  have hBridge2 : q11EdgeS003G000082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082P02LogY = N3.frac (-111024845027) (2087998410525) := rfl
  have hInt4 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111024845027 : Int) * (-111024845027 : Int) * (4359737362354926430775625 : Int) = (12326516213269366630729 : Int) * 2087998410525 * 2087998410525 := rfl
  have hBridge8 : (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogY) = N3.frac (12326516213269366630729) (4359737362354926430775625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P02LogY ^ 2) = (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogY) := pow_two q11EdgeS003G000082P02LogY
  have hBridge10 : (q11EdgeS003G000082P02LogY ^ 2) = N3.frac (12326516213269366630729) (4359737362354926430775625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (12326516213269366630729 : Int) * (4359737362354926430775625 : Int) = (12326516213269366630729 : Int) * 1 * 4359737362354926430775625 := rfl
  have hBridge15 : (q11EdgeS003G000082P02LogP0 * (q11EdgeS003G000082P02LogY ^ 2)) = N3.frac (12326516213269366630729) (4359737362354926430775625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12326516213269366630729 : Int) * 4359737362354926430775625 = (12326516213269366630729 : Int) * 4359737362354926430775625 := rfl
  have hBridge19 : (q11EdgeS003G000082P02LogP0 * (q11EdgeS003G000082P02LogY ^ 2)) = q11EdgeS003G000082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P02LogY ^ 2) 0 q11EdgeS003G000082P02LogP0 q11EdgeS003G000082P02LogP1 q11EdgeS003G000082P02LogP0_exact hBridge19
theorem q11EdgeS003G000082P02LogP2_exact : (q11EdgeS003G000082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G000082P02LogP2 := by
  have hBridge1 : q11EdgeS003G000082P02LogP2 = N3.frac (151943001955992565650916963400304293447071441) (19007309868713491086153570674065624525139094140625) := rfl
  have hBridge2 : q11EdgeS003G000082P02LogP1 = N3.frac (12326516213269366630729) (4359737362354926430775625) := rfl
  have hBridge3 : q11EdgeS003G000082P02LogY = N3.frac (-111024845027) (2087998410525) := rfl
  have hInt4 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111024845027 : Int) * (-111024845027 : Int) * (4359737362354926430775625 : Int) = (12326516213269366630729 : Int) * 2087998410525 * 2087998410525 := rfl
  have hBridge8 : (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogY) = N3.frac (12326516213269366630729) (4359737362354926430775625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P02LogY ^ 2) = (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogY) := pow_two q11EdgeS003G000082P02LogY
  have hBridge10 : (q11EdgeS003G000082P02LogY ^ 2) = N3.frac (12326516213269366630729) (4359737362354926430775625) := hBridge9.trans hBridge8
  have hInt11 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19007309868713491086153570674065624525139094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12326516213269366630729 : Int) * (12326516213269366630729 : Int) * (19007309868713491086153570674065624525139094140625 : Int) = (151943001955992565650916963400304293447071441 : Int) * 4359737362354926430775625 * 4359737362354926430775625 := rfl
  have hBridge15 : (q11EdgeS003G000082P02LogP1 * (q11EdgeS003G000082P02LogY ^ 2)) = N3.frac (151943001955992565650916963400304293447071441) (19007309868713491086153570674065624525139094140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19007309868713491086153570674065624525139094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19007309868713491086153570674065624525139094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (151943001955992565650916963400304293447071441 : Int) * 19007309868713491086153570674065624525139094140625 = (151943001955992565650916963400304293447071441 : Int) * 19007309868713491086153570674065624525139094140625 := rfl
  have hBridge19 : (q11EdgeS003G000082P02LogP1 * (q11EdgeS003G000082P02LogY ^ 2)) = q11EdgeS003G000082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P02LogY ^ 2) 1 q11EdgeS003G000082P02LogP1 q11EdgeS003G000082P02LogP2 q11EdgeS003G000082P02LogP1_exact hBridge19
theorem q11EdgeS003G000082P02LogP3_exact : (q11EdgeS003G000082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G000082P02LogP3 := by
  have hBridge1 : q11EdgeS003G000082P02LogP3 = N3.frac (1872927877103361447503230421810938321509327549674963480354328910489) (82866878992487718612106475738397638476909085924218308490326959111572265625) := rfl
  have hBridge2 : q11EdgeS003G000082P02LogP2 = N3.frac (151943001955992565650916963400304293447071441) (19007309868713491086153570674065624525139094140625) := rfl
  have hBridge3 : q11EdgeS003G000082P02LogY = N3.frac (-111024845027) (2087998410525) := rfl
  have hInt4 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111024845027 : Int) * (-111024845027 : Int) * (4359737362354926430775625 : Int) = (12326516213269366630729 : Int) * 2087998410525 * 2087998410525 := rfl
  have hBridge8 : (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogY) = N3.frac (12326516213269366630729) (4359737362354926430775625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P02LogY ^ 2) = (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogY) := pow_two q11EdgeS003G000082P02LogY
  have hBridge10 : (q11EdgeS003G000082P02LogY ^ 2) = N3.frac (12326516213269366630729) (4359737362354926430775625) := hBridge9.trans hBridge8
  have hInt11 : (19007309868713491086153570674065624525139094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (82866878992487718612106475738397638476909085924218308490326959111572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (151943001955992565650916963400304293447071441 : Int) * (12326516213269366630729 : Int) * (82866878992487718612106475738397638476909085924218308490326959111572265625 : Int) = (1872927877103361447503230421810938321509327549674963480354328910489 : Int) * 19007309868713491086153570674065624525139094140625 * 4359737362354926430775625 := rfl
  have hBridge15 : (q11EdgeS003G000082P02LogP2 * (q11EdgeS003G000082P02LogY ^ 2)) = N3.frac (1872927877103361447503230421810938321509327549674963480354328910489) (82866878992487718612106475738397638476909085924218308490326959111572265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (82866878992487718612106475738397638476909085924218308490326959111572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (82866878992487718612106475738397638476909085924218308490326959111572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1872927877103361447503230421810938321509327549674963480354328910489 : Int) * 82866878992487718612106475738397638476909085924218308490326959111572265625 = (1872927877103361447503230421810938321509327549674963480354328910489 : Int) * 82866878992487718612106475738397638476909085924218308490326959111572265625 := rfl
  have hBridge19 : (q11EdgeS003G000082P02LogP2 * (q11EdgeS003G000082P02LogY ^ 2)) = q11EdgeS003G000082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P02LogY ^ 2) 2 q11EdgeS003G000082P02LogP2 q11EdgeS003G000082P02LogP3 q11EdgeS003G000082P02LogP2_exact hBridge19
theorem q11EdgeS003G000082P02LogP4_exact : (q11EdgeS003G000082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G000082P02LogP4 := by
  have hBridge1 : q11EdgeS003G000082P02LogP4 = N3.frac (23086675843398760631301469221521577628894278602098998332772944591666449419865299357816481) (361277828445293269749662673603226515442575489170717507815018923777650195661336944836206207275390625) := rfl
  have hBridge2 : q11EdgeS003G000082P02LogP3 = N3.frac (1872927877103361447503230421810938321509327549674963480354328910489) (82866878992487718612106475738397638476909085924218308490326959111572265625) := rfl
  have hBridge3 : q11EdgeS003G000082P02LogY = N3.frac (-111024845027) (2087998410525) := rfl
  have hInt4 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111024845027 : Int) * (-111024845027 : Int) * (4359737362354926430775625 : Int) = (12326516213269366630729 : Int) * 2087998410525 * 2087998410525 := rfl
  have hBridge8 : (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogY) = N3.frac (12326516213269366630729) (4359737362354926430775625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P02LogY ^ 2) = (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogY) := pow_two q11EdgeS003G000082P02LogY
  have hBridge10 : (q11EdgeS003G000082P02LogY ^ 2) = N3.frac (12326516213269366630729) (4359737362354926430775625) := hBridge9.trans hBridge8
  have hInt11 : (82866878992487718612106475738397638476909085924218308490326959111572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (361277828445293269749662673603226515442575489170717507815018923777650195661336944836206207275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1872927877103361447503230421810938321509327549674963480354328910489 : Int) * (12326516213269366630729 : Int) * (361277828445293269749662673603226515442575489170717507815018923777650195661336944836206207275390625 : Int) = (23086675843398760631301469221521577628894278602098998332772944591666449419865299357816481 : Int) * 82866878992487718612106475738397638476909085924218308490326959111572265625 * 4359737362354926430775625 := rfl
  have hBridge15 : (q11EdgeS003G000082P02LogP3 * (q11EdgeS003G000082P02LogY ^ 2)) = N3.frac (23086675843398760631301469221521577628894278602098998332772944591666449419865299357816481) (361277828445293269749662673603226515442575489170717507815018923777650195661336944836206207275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (361277828445293269749662673603226515442575489170717507815018923777650195661336944836206207275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (361277828445293269749662673603226515442575489170717507815018923777650195661336944836206207275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23086675843398760631301469221521577628894278602098998332772944591666449419865299357816481 : Int) * 361277828445293269749662673603226515442575489170717507815018923777650195661336944836206207275390625 = (23086675843398760631301469221521577628894278602098998332772944591666449419865299357816481 : Int) * 361277828445293269749662673603226515442575489170717507815018923777650195661336944836206207275390625 := rfl
  have hBridge19 : (q11EdgeS003G000082P02LogP3 * (q11EdgeS003G000082P02LogY ^ 2)) = q11EdgeS003G000082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P02LogY ^ 2) 3 q11EdgeS003G000082P02LogP3 q11EdgeS003G000082P02LogP4 q11EdgeS003G000082P02LogP3_exact hBridge19
theorem q11EdgeS003G000082P02LogP5_exact : (q11EdgeS003G000082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G000082P02LogP5 := by
  have hBridge1 : q11EdgeS003G000082P02LogP5 = N3.frac (284578284094149052032512594237074260950372184352380151324778117965131989886539450981842753694144445877277244649) (1575076446863398491343205251227953161919896860463879269585679026105771272589208527763260916062482802687708110904693603515625) := rfl
  have hBridge2 : q11EdgeS003G000082P02LogP4 = N3.frac (23086675843398760631301469221521577628894278602098998332772944591666449419865299357816481) (361277828445293269749662673603226515442575489170717507815018923777650195661336944836206207275390625) := rfl
  have hBridge3 : q11EdgeS003G000082P02LogY = N3.frac (-111024845027) (2087998410525) := rfl
  have hInt4 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111024845027 : Int) * (-111024845027 : Int) * (4359737362354926430775625 : Int) = (12326516213269366630729 : Int) * 2087998410525 * 2087998410525 := rfl
  have hBridge8 : (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogY) = N3.frac (12326516213269366630729) (4359737362354926430775625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P02LogY ^ 2) = (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogY) := pow_two q11EdgeS003G000082P02LogY
  have hBridge10 : (q11EdgeS003G000082P02LogY ^ 2) = N3.frac (12326516213269366630729) (4359737362354926430775625) := hBridge9.trans hBridge8
  have hInt11 : (361277828445293269749662673603226515442575489170717507815018923777650195661336944836206207275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1575076446863398491343205251227953161919896860463879269585679026105771272589208527763260916062482802687708110904693603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23086675843398760631301469221521577628894278602098998332772944591666449419865299357816481 : Int) * (12326516213269366630729 : Int) * (1575076446863398491343205251227953161919896860463879269585679026105771272589208527763260916062482802687708110904693603515625 : Int) = (284578284094149052032512594237074260950372184352380151324778117965131989886539450981842753694144445877277244649 : Int) * 361277828445293269749662673603226515442575489170717507815018923777650195661336944836206207275390625 * 4359737362354926430775625 := rfl
  have hBridge15 : (q11EdgeS003G000082P02LogP4 * (q11EdgeS003G000082P02LogY ^ 2)) = N3.frac (284578284094149052032512594237074260950372184352380151324778117965131989886539450981842753694144445877277244649) (1575076446863398491343205251227953161919896860463879269585679026105771272589208527763260916062482802687708110904693603515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1575076446863398491343205251227953161919896860463879269585679026105771272589208527763260916062482802687708110904693603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1575076446863398491343205251227953161919896860463879269585679026105771272589208527763260916062482802687708110904693603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (284578284094149052032512594237074260950372184352380151324778117965131989886539450981842753694144445877277244649 : Int) * 1575076446863398491343205251227953161919896860463879269585679026105771272589208527763260916062482802687708110904693603515625 = (284578284094149052032512594237074260950372184352380151324778117965131989886539450981842753694144445877277244649 : Int) * 1575076446863398491343205251227953161919896860463879269585679026105771272589208527763260916062482802687708110904693603515625 := rfl
  have hBridge19 : (q11EdgeS003G000082P02LogP4 * (q11EdgeS003G000082P02LogY ^ 2)) = q11EdgeS003G000082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P02LogY ^ 2) 4 q11EdgeS003G000082P02LogP4 q11EdgeS003G000082P02LogP5 q11EdgeS003G000082P02LogP4_exact hBridge19
theorem q11EdgeS003G000082P02LogP6_exact : (q11EdgeS003G000082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G000082P02LogP6 := by
  have hBridge1 : q11EdgeS003G000082P02LogP6 = N3.frac (3507858832830904201882428197958313470163655314734608329221831595958956689471153882609315906927753588788434072024076860248321774219121) (6866919633955602374487384891911356978231874098701997212936727925755453375267449391298436389298527147803040995376938192929585437741339206695556640625) := rfl
  have hBridge2 : q11EdgeS003G000082P02LogP5 = N3.frac (284578284094149052032512594237074260950372184352380151324778117965131989886539450981842753694144445877277244649) (1575076446863398491343205251227953161919896860463879269585679026105771272589208527763260916062482802687708110904693603515625) := rfl
  have hBridge3 : q11EdgeS003G000082P02LogY = N3.frac (-111024845027) (2087998410525) := rfl
  have hInt4 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111024845027 : Int) * (-111024845027 : Int) * (4359737362354926430775625 : Int) = (12326516213269366630729 : Int) * 2087998410525 * 2087998410525 := rfl
  have hBridge8 : (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogY) = N3.frac (12326516213269366630729) (4359737362354926430775625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P02LogY ^ 2) = (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogY) := pow_two q11EdgeS003G000082P02LogY
  have hBridge10 : (q11EdgeS003G000082P02LogY ^ 2) = N3.frac (12326516213269366630729) (4359737362354926430775625) := hBridge9.trans hBridge8
  have hInt11 : (1575076446863398491343205251227953161919896860463879269585679026105771272589208527763260916062482802687708110904693603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6866919633955602374487384891911356978231874098701997212936727925755453375267449391298436389298527147803040995376938192929585437741339206695556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (284578284094149052032512594237074260950372184352380151324778117965131989886539450981842753694144445877277244649 : Int) * (12326516213269366630729 : Int) * (6866919633955602374487384891911356978231874098701997212936727925755453375267449391298436389298527147803040995376938192929585437741339206695556640625 : Int) = (3507858832830904201882428197958313470163655314734608329221831595958956689471153882609315906927753588788434072024076860248321774219121 : Int) * 1575076446863398491343205251227953161919896860463879269585679026105771272589208527763260916062482802687708110904693603515625 * 4359737362354926430775625 := rfl
  have hBridge15 : (q11EdgeS003G000082P02LogP5 * (q11EdgeS003G000082P02LogY ^ 2)) = N3.frac (3507858832830904201882428197958313470163655314734608329221831595958956689471153882609315906927753588788434072024076860248321774219121) (6866919633955602374487384891911356978231874098701997212936727925755453375267449391298436389298527147803040995376938192929585437741339206695556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6866919633955602374487384891911356978231874098701997212936727925755453375267449391298436389298527147803040995376938192929585437741339206695556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6866919633955602374487384891911356978231874098701997212936727925755453375267449391298436389298527147803040995376938192929585437741339206695556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3507858832830904201882428197958313470163655314734608329221831595958956689471153882609315906927753588788434072024076860248321774219121 : Int) * 6866919633955602374487384891911356978231874098701997212936727925755453375267449391298436389298527147803040995376938192929585437741339206695556640625 = (3507858832830904201882428197958313470163655314734608329221831595958956689471153882609315906927753588788434072024076860248321774219121 : Int) * 6866919633955602374487384891911356978231874098701997212936727925755453375267449391298436389298527147803040995376938192929585437741339206695556640625 := rfl
  have hBridge19 : (q11EdgeS003G000082P02LogP5 * (q11EdgeS003G000082P02LogY ^ 2)) = q11EdgeS003G000082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P02LogY ^ 2) 5 q11EdgeS003G000082P02LogP5 q11EdgeS003G000082P02LogP6 q11EdgeS003G000082P02LogP5_exact hBridge19
def q11EdgeS003G000082P02LogPositive : QI := ⟨((703604014777 : Rat) / 549755813888), ((351802007389 : Rat) / 274877906944)⟩
theorem q11EdgeS003G000082P02LogPositive_exact : logPos q11EdgeS003G000082P02LogArgument q11EdgeS003G000082P02LogK = q11EdgeS003G000082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G000082P02LogArgument q11EdgeS003G000082P02LogK q11EdgeS003G000082P02LogDown q11EdgeS003G000082P02LogUp q11EdgeS003G000082P02LogY q11EdgeS003G000082P02LogH0 q11EdgeS003G000082P02LogP6 q11EdgeS003G000082P02LogPositive
    q11EdgeS003G000082P02LogDown_exact q11EdgeS003G000082P02LogUp_exact q11EdgeS003G000082P02LogY_exact q11EdgeS003G000082P02LogH0_exact q11EdgeS003G000082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P02LogDown = N3.frac (988486782749) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G000082P02LogUp = N3.frac (494243391375) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G000082P02LogY = N3.frac (-111024845027) (2087998410525) := rfl
  have hBridge7 : q11EdgeS003G000082P02LogH0 = N3.frac (40465127330969495981572290606816971475982163645279222082865967839964825143995275662473006082884997238128287771148610120073556) (40426962136160561277808934781517464489277352751906234586032428336714795996456352212590363512270391935651174846553802490234375) := rfl
  have hBridge8 : q11EdgeS003G000082P02LogP6 = N3.frac (3507858832830904201882428197958313470163655314734608329221831595958956689471153882609315906927753588788434072024076860248321774219121) (6866919633955602374487384891911356978231874098701997212936727925755453375267449391298436389298527147803040995376938192929585437741339206695556640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (988486782749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 988486782748 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G000082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2087998410525 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2087998410524 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-111024845027 : Int) * 1 < (0 : Int) * 2087998410525 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111024845026 rfl
  have hBridge16 : q11EdgeS003G000082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G000082P02LogY) = N3.frac (111024845027) (2087998410525) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-111024845027) (2087998410525))
  have hInt18 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40426962136160561277808934781517464489277352751906234586032428336714795996456352212590363512270391935651174846553802490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84411432682657610574256918778451854001139243451859952479473491733166463540850496952428245906552534695658431160453200373504161834716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-111024845027 : Int) * (40465127330969495981572290606816971475982163645279222082865967839964825143995275662473006082884997238128287771148610120073556 : Int) * (84411432682657610574256918778451854001139243451859952479473491733166463540850496952428245906552534695658431160453200373504161834716796875 : Int) = (-4492634490918710429018362812419262047874399171333279031893310231444460648743228440046210259923135135426516165336633680367610416740806012 : Int) * 2087998410525 * 40426962136160561277808934781517464489277352751906234586032428336714795996456352212590363512270391935651174846553802490234375 := rfl
  have hBridge22 : (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogH0) = N3.frac (-4492634490918710429018362812419262047874399171333279031893310231444460648743228440046210259923135135426516165336633680367610416740806012) (84411432682657610574256918778451854001139243451859952479473491733166463540850496952428245906552534695658431160453200373504161834716796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (84411432682657610574256918778451854001139243451859952479473491733166463540850496952428245906552534695658431160453200373504161834716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84411432682657610574256918778451854001139243451859952479473491733166463540850496952428245906552534695658431160453200373504161834716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4492634490918710429018362812419262047874399171333279031893310231444460648743228440046210259923135135426516165336633680367610416740806012 : Int) * (84411432682657610574256918778451854001139243451859952479473491733166463540850496952428245906552534695658431160453200373504161834716796875 : Int) = (-8985268981837420858036725624838524095748798342666558063786620462888921297486456880092420519846270270853032330673267360735220833481612024 : Int) * 1 * 84411432682657610574256918778451854001139243451859952479473491733166463540850496952428245906552534695658431160453200373504161834716796875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogH0)) = N3.frac (-8985268981837420858036725624838524095748798342666558063786620462888921297486456880092420519846270270853032330673267360735220833481612024) (84411432682657610574256918778451854001139243451859952479473491733166463540850496952428245906552534695658431160453200373504161834716796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6866919633955602374487384891911356978231874098701997212936727925755453375267449391298436389298527147803040995376938192929585437741339206695556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14338117280902212576348575465974812299744020142981687146254867876371766857409180675802013946773144804336311344108460820078140187251102609665186703205108642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (111024845027 : Int) * (3507858832830904201882428197958313470163655314734608329221831595958956689471153882609315906927753588788434072024076860248321774219121 : Int) * (14338117280902212576348575465974812299744020142981687146254867876371766857409180675802013946773144804336311344108460820078140187251102609665186703205108642578125 : Int) = (389459483291644238710279712352776630831206419646254799385397248446435245901139822403568648953139797880478977536479689621806661719507592965161267 : Int) * 2087998410525 * 6866919633955602374487384891911356978231874098701997212936727925755453375267449391298436389298527147803040995376938192929585437741339206695556640625 := rfl
  have hBridge32 : ((-q11EdgeS003G000082P02LogY) * q11EdgeS003G000082P02LogP6) = N3.frac (389459483291644238710279712352776630831206419646254799385397248446435245901139822403568648953139797880478977536479689621806661719507592965161267) (14338117280902212576348575465974812299744020142981687146254867876371766857409180675802013946773144804336311344108460820078140187251102609665186703205108642578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2087998410525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-111024845027 : Int) * (-111024845027 : Int) * (4359737362354926430775625 : Int) = (12326516213269366630729 : Int) * 2087998410525 * 2087998410525 := rfl
  have hBridge37 : (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogY) = N3.frac (12326516213269366630729) (4359737362354926430775625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G000082P02LogY ^ 2) = (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogY) := pow_two q11EdgeS003G000082P02LogY
  have hBridge39 : (q11EdgeS003G000082P02LogY ^ 2) = N3.frac (12326516213269366630729) (4359737362354926430775625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4359737362354926430775625 - (12326516213269366630729 : Int) * 1) * (4359737362354926430775625 : Int) = (4347410846141657064144896 : Int) * 1 * 4359737362354926430775625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G000082P02LogY ^ 2)) = N3.frac (4347410846141657064144896) (4359737362354926430775625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14338117280902212576348575465974812299744020142981687146254867876371766857409180675802013946773144804336311344108460820078140187251102609665186703205108642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4359737362354926430775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14297578362971768105807478579318452236791067400467442883203705000917467128578107982679427882597607729749664920152709839668101876706223063040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4347410846141657064144896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (389459483291644238710279712352776630831206419646254799385397248446435245901139822403568648953139797880478977536479689621806661719507592965161267 : Int) * 4359737362354926430775625 * (14297578362971768105807478579318452236791067400467442883203705000917467128578107982679427882597607729749664920152709839668101876706223063040000000000000000000000 : Int) = (389459483291644238710279712352776630831206419646254799385397248446435245901139822403568648953139797880478977536479689621806661719507592965161267 : Int) * 14338117280902212576348575465974812299744020142981687146254867876371766857409180675802013946773144804336311344108460820078140187251102609665186703205108642578125 * (4347410846141657064144896 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G000082P02LogY) * q11EdgeS003G000082P02LogP6) / ((1 : Rat) - (q11EdgeS003G000082P02LogY ^ 2))) = N3.frac (389459483291644238710279712352776630831206419646254799385397248446435245901139822403568648953139797880478977536479689621806661719507592965161267) (14297578362971768105807478579318452236791067400467442883203705000917467128578107982679427882597607729749664920152709839668101876706223063040000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14297578362971768105807478579318452236791067400467442883203705000917467128578107982679427882597607729749664920152709839668101876706223063040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7148789181485884052903739289659226118395533700233721441601852500458733564289053991339713941298803864874832460076354919834050938353111531520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (389459483291644238710279712352776630831206419646254799385397248446435245901139822403568648953139797880478977536479689621806661719507592965161267 : Int) * (7148789181485884052903739289659226118395533700233721441601852500458733564289053991339713941298803864874832460076354919834050938353111531520000000000000000000000 : Int) = (389459483291644238710279712352776630831206419646254799385397248446435245901139822403568648953139797880478977536479689621806661719507592965161267 : Int) * 1 * 14297578362971768105807478579318452236791067400467442883203705000917467128578107982679427882597607729749664920152709839668101876706223063040000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G000082P02LogY) * q11EdgeS003G000082P02LogP6) / ((1 : Rat) - (q11EdgeS003G000082P02LogY ^ 2)))) = N3.frac (389459483291644238710279712352776630831206419646254799385397248446435245901139822403568648953139797880478977536479689621806661719507592965161267) (7148789181485884052903739289659226118395533700233721441601852500458733564289053991339713941298803864874832460076354919834050938353111531520000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G000082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G000082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G000082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G000082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((494243391375 : Int) * 1099511627776 - (988486782749 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G000082P02LogUp - q11EdgeS003G000082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (988486782749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (988486782749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (988486782749 : Int) = (1 : Int) * 1099511627776 * (988486782749 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G000082P02LogUp - q11EdgeS003G000082P02LogDown) / q11EdgeS003G000082P02LogDown) = N3.frac (1) (988486782749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (84411432682657610574256918778451854001139243451859952479473491733166463540850496952428245906552534695658431160453200373504161834716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7148789181485884052903739289659226118395533700233721441601852500458733564289053991339713941298803864874832460076354919834050938353111531520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (110091353394882614414717585060752082223291218983599310200668528507064496890051431466631594696001579519072419885175865765444384450637917585408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8985268981837420858036725624838524095748798342666558063786620462888921297486456880092420519846270270853032330673267360735220833481612024 : Int) * 7148789181485884052903739289659226118395533700233721441601852500458733564289053991339713941298803864874832460076354919834050938353111531520000000000000000000000 - (389459483291644238710279712352776630831206419646254799385397248446435245901139822403568648953139797880478977536479689621806661719507592965161267 : Int) * 84411432682657610574256918778451854001139243451859952479473491733166463540850496952428245906552534695658431160453200373504161834716796875) * (110091353394882614414717585060752082223291218983599310200668528507064496890051431466631594696001579519072419885175865765444384450637917585408000000000000000000000 : Int) = (-11718796748142068179100475235188261620705054812762830259615625170626726910037208141006246573180182102081137328729124815059414088550360395882192756175458421032363 : Int) * 84411432682657610574256918778451854001139243451859952479473491733166463540850496952428245906552534695658431160453200373504161834716796875 * 7148789181485884052903739289659226118395533700233721441601852500458733564289053991339713941298803864874832460076354919834050938353111531520000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082P02LogY) * q11EdgeS003G000082P02LogP6) / ((1 : Rat) - (q11EdgeS003G000082P02LogY ^ 2))))) = N3.frac (-11718796748142068179100475235188261620705054812762830259615625170626726910037208141006246573180182102081137328729124815059414088550360395882192756175458421032363) (110091353394882614414717585060752082223291218983599310200668528507064496890051431466631594696001579519072419885175865765444384450637917585408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G000082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (110091353394882614414717585060752082223291218983599310200668528507064496890051431466631594696001579519072419885175865765444384450637917585408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (110091353394882614414717585060752082223291218983599310200668528507064496890051431466631594696001579519072419885175865765444384450637917585408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-11718796748142068179100475235188261620705054812762830259615625170626726910037208141006246573180182102081137328729124815059414088550360395882192756175458421032363 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 110091353394882614414717585060752082223291218983599310200668528507064496890051431466631594696001579519072419885175865765444384450637917585408000000000000000000000) * (110091353394882614414717585060752082223291218983599310200668528507064496890051431466631594696001579519072419885175865765444384450637917585408000000000000000000000 : Int) = (140900225671240826927744891753038492374727505548221479767202864125538212395163260974062227394946318941901951782697497914564706504025909950348840593492197747341909 : Int) * 110091353394882614414717585060752082223291218983599310200668528507064496890051431466631594696001579519072419885175865765444384450637917585408000000000000000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082P02LogY) * q11EdgeS003G000082P02LogP6) / ((1 : Rat) - (q11EdgeS003G000082P02LogY ^ 2))))) + ((q11EdgeS003G000082P02LogK : Rat) * L2.lo)) = N3.frac (140900225671240826927744891753038492374727505548221479767202864125538212395163260974062227394946318941901951782697497914564706504025909950348840593492197747341909) (110091353394882614414717585060752082223291218983599310200668528507064496890051431466631594696001579519072419885175865765444384450637917585408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (84411432682657610574256918778451854001139243451859952479473491733166463540850496952428245906552534695658431160453200373504161834716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7148789181485884052903739289659226118395533700233721441601852500458733564289053991339713941298803864874832460076354919834050938353111531520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (550456766974413072073587925303760411116456094917996551003342642535322484450257157333157973480007897595362099425879328827221922253189587927040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8985268981837420858036725624838524095748798342666558063786620462888921297486456880092420519846270270853032330673267360735220833481612024 : Int) * 7148789181485884052903739289659226118395533700233721441601852500458733564289053991339713941298803864874832460076354919834050938353111531520000000000000000000000 + (389459483291644238710279712352776630831206419646254799385397248446435245901139822403568648953139797880478977536479689621806661719507592965161267 : Int) * 84411432682657610574256918778451854001139243451859952479473491733166463540850496952428245906552534695658431160453200373504161834716796875) * (550456766974413072073587925303760411116456094917996551003342642535322484450257157333157973480007897595362099425879328827221922253189587927040000000000000000000000 : Int) = (-58593983740710280918741949262728546720449571736213003292289500329894529199009779954003364090368260360833747860116750481534529824879600221185058976707975470326697 : Int) * 84411432682657610574256918778451854001139243451859952479473491733166463540850496952428245906552534695658431160453200373504161834716796875 * 7148789181485884052903739289659226118395533700233721441601852500458733564289053991339713941298803864874832460076354919834050938353111531520000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082P02LogY) * q11EdgeS003G000082P02LogP6) / ((1 : Rat) - (q11EdgeS003G000082P02LogY ^ 2))))) = N3.frac (-58593983740710280918741949262728546720449571736213003292289500329894529199009779954003364090368260360833747860116750481534529824879600221185058976707975470326697) (550456766974413072073587925303760411116456094917996551003342642535322484450257157333157973480007897595362099425879328827221922253189587927040000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (550456766974413072073587925303760411116456094917996551003342642535322484450257157333157973480007897595362099425879328827221922253189587927040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (988486782749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (550456766974413072073587925303760411116456094917996551003342642535322484450257157333157973480007897595362099425879328827221922253189587927040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-58593983740710280918741949262728546720449571736213003292289500329894529199009779954003364090368260360833747860116750481534529824879600221185058976707975470326697 : Int) * 988486782749 + (1 : Int) * 550456766974413072073587925303760411116456094917996551003342642535322484450257157333157973480007897595362099425879328827221922253189587927040000000000000000000000) * (550456766974413072073587925303760411116456094917996551003342642535322484450257157333157973480007897595362099425879328827221922253189587927040000000000000000000000 : Int) = (-58593983740153412808231070567639491111123216819176777043532374217221577762271921927355920770914522913478423942870657771102559790996358708225058976707975470326697 : Int) * 550456766974413072073587925303760411116456094917996551003342642535322484450257157333157973480007897595362099425879328827221922253189587927040000000000000000000000 * 988486782749 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082P02LogY) * q11EdgeS003G000082P02LogP6) / ((1 : Rat) - (q11EdgeS003G000082P02LogY ^ 2))))) + ((q11EdgeS003G000082P02LogUp - q11EdgeS003G000082P02LogDown) / q11EdgeS003G000082P02LogDown)) = N3.frac (-58593983740153412808231070567639491111123216819176777043532374217221577762271921927355920770914522913478423942870657771102559790996358708225058976707975470326697) (550456766974413072073587925303760411116456094917996551003342642535322484450257157333157973480007897595362099425879328827221922253189587927040000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G000082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (550456766974413072073587925303760411116456094917996551003342642535322484450257157333157973480007897595362099425879328827221922253189587927040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (550456766974413072073587925303760411116456094917996551003342642535322484450257157333157973480007897595362099425879328827221922253189587927040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-58593983740153412808231070567639491111123216819176777043532374217221577762271921927355920770914522913478423942870657771102559790996358708225058976707975470326697 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 550456766974413072073587925303760411116456094917996551003342642535322484450257157333157973480007897595362099425879328827221922253189587927040000000000000000000000) * (550456766974413072073587925303760411116456094917996551003342642535322484450257157333157973480007897595362099425879328827221922253189587927040000000000000000000000 : Int) = (704501128356761062727096677907443105010186760836352293912792984453439111865737108933057094038618496621103337561222471672208767370736751680584551616136684547398743 : Int) * 550456766974413072073587925303760411116456094917996551003342642535322484450257157333157973480007897595362099425879328827221922253189587927040000000000000000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082P02LogY) * q11EdgeS003G000082P02LogP6) / ((1 : Rat) - (q11EdgeS003G000082P02LogY ^ 2))))) + ((q11EdgeS003G000082P02LogUp - q11EdgeS003G000082P02LogDown) / q11EdgeS003G000082P02LogDown)) + ((q11EdgeS003G000082P02LogK : Rat) * L2.hi)) = N3.frac (704501128356761062727096677907443105010186760836352293912792984453439111865737108933057094038618496621103337561222471672208767370736751680584551616136684547398743) (550456766974413072073587925303760411116456094917996551003342642535322484450257157333157973480007897595362099425879328827221922253189587927040000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (110091353394882614414717585060752082223291218983599310200668528507064496890051431466631594696001579519072419885175865765444384450637917585408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1407208029554 : Int) * 110091353394882614414717585060752082223291218983599310200668528507064496890051431466631594696001579519072419885175865765444384450637917585408000000000000000000000 ≤ (140900225671240826927744891753038492374727505548221479767202864125538212395163260974062227394946318941901951782697497914564706504025909950348840593492197747341909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45911547366389217517945938181375679143566530448298339152966685255540962987736284332546818444334029540333965698407640764601763107811876836920257535582741813264384 rfl
  have hInt115 : (140900225671240826927744891753038492374727505548221479767202864125538212395163260974062227394946318941901951782697497914564706504025909950348840593492197747341909 : Int) * 1099511627776 < ((1407208029554 : Int)+1) * 110091353394882614414717585060752082223291218983599310200668528507064496890051431466631594696001579519072419885175865765444384450637917585408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64179806028493396896771646879376403079724688535300971047701843251523533902315147134084776251667549978738454186768225000842621342826040748487742464417258186735615 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082P02LogY) * q11EdgeS003G000082P02LogP6) / ((1 : Rat) - (q11EdgeS003G000082P02LogY ^ 2))))) + ((q11EdgeS003G000082P02LogK : Rat) * L2.lo))) = N3.frac (1407208029554) 1099511627776 := root129_rdn_cert (1407208029554 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (550456766974413072073587925303760411116456094917996551003342642535322484450257157333157973480007897595362099425879328827221922253189587927040000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1407208029556 : Int)-1) * 550456766974413072073587925303760411116456094917996551003342642535322484450257157333157973480007897595362099425879328827221922253189587927040000000000000000000000 < (704501128356761062727096677907443105010186760836352293912792984453439111865737108933057094038618496621103337561222471672208767370736751680584551616136684547398743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 291449878857847662789532896853247504718541988546732306276016739066863221244985556006869265123563955226474792619440254486955668053848458990337535218217742466285567 rfl
  have hInt119 : (704501128356761062727096677907443105010186760836352293912792984453439111865737108933057094038618496621103337561222471672208767370736751680584551616136684547398743 : Int) * 1099511627776 ≤ (1407208029556 : Int) * 550456766974413072073587925303760411116456094917996551003342642535322484450257157333157973480007897595362099425879328827221922253189587927040000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 259006888116565409284055028450512906397914106371264244727325903468459263205271601326288708356443942368887306806439074340266254199341128936702464781782257533714432 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082P02LogY) * q11EdgeS003G000082P02LogP6) / ((1 : Rat) - (q11EdgeS003G000082P02LogY ^ 2))))) + ((q11EdgeS003G000082P02LogUp - q11EdgeS003G000082P02LogDown) / q11EdgeS003G000082P02LogDown)) + ((q11EdgeS003G000082P02LogK : Rat) * L2.hi))) = N3.frac (1407208029556) 1099511627776 := root129_rup_cert (1407208029556 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G000082P02LogPositive.lo = N3.frac (703604014777) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G000082P02LogPositive.hi = N3.frac (351802007389) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1407208029554 : Int) * 549755813888 = (703604014777 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082P02LogY) * q11EdgeS003G000082P02LogP6) / ((1 : Rat) - (q11EdgeS003G000082P02LogY ^ 2))))) + ((q11EdgeS003G000082P02LogK : Rat) * L2.lo))) = q11EdgeS003G000082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1407208029556 : Int) * 274877906944 = (351802007389 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G000082P02LogY * q11EdgeS003G000082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082P02LogY) * q11EdgeS003G000082P02LogP6) / ((1 : Rat) - (q11EdgeS003G000082P02LogY ^ 2))))) + ((q11EdgeS003G000082P02LogUp - q11EdgeS003G000082P02LogDown) / q11EdgeS003G000082P02LogDown)) + ((q11EdgeS003G000082P02LogK : Rat) * L2.hi))) = q11EdgeS003G000082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G000082P02LogValue : QI := ⟨((703604014777 : Rat) / 549755813888), ((351802007389 : Rat) / 274877906944)⟩
theorem q11EdgeS003G000082P02LogValue_exact : logI q11EdgeS003G000082P02LogArgument = q11EdgeS003G000082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G000082P02LogArgument q11EdgeS003G000082P02LogK q11EdgeS003G000082P02LogPositive q11EdgeS003G000082P02LogValue q11EdgeS003G000082P02LogK_exact q11EdgeS003G000082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P02LogArgument = N3.frac (91453644628317031332132448794685310727183401) (25431383460590469848806464288075360025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25431383460590469848806464288075360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25431383460590469848806464288075360024999999 rfl
  have hInt7 : (0 : Int) * 25431383460590469848806464288075360025000000 < (91453644628317031332132448794685310727183401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91453644628317031332132448794685310727183400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G000082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082P02LogPositive.lo = N3.frac (703604014777) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G000082P02LogPositive.hi = N3.frac (351802007389) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G000082P02LogValue.lo = N3.frac (703604014777) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G000082P02LogValue.hi = N3.frac (351802007389) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (703604014777 : Int) * 549755813888 = (703604014777 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G000082P02LogPositive.lo = q11EdgeS003G000082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (351802007389 : Int) * 274877906944 = (351802007389 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G000082P02LogPositive.hi = q11EdgeS003G000082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G000082P02AtanMagnitude : Rat := ((9504071411412782009549 : Rat) / 1061259268550000000000)
def q11EdgeS003G000082P02AtanReduced : Rat := ((1061259268550000000000 : Rat) / 9504071411412782009549)
def q11EdgeS003G000082P02AtanRatio : Rat := ((1061259268550000000000 : Rat) / 9504071411412782009549)
def q11EdgeS003G000082P02AtanDown : Rat := ((122775477513 : Rat) / 1099511627776)
def q11EdgeS003G000082P02AtanUp : Rat := ((61387738757 : Rat) / 549755813888)
def q11EdgeS003G000082P02AtanIndex : Nat := 0
theorem q11EdgeS003G000082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G000082P02AtanArgument = q11EdgeS003G000082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G000082P02AtanArgument = N3.frac (9504071411412782009549) (1061259268550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt5 : (0 : Int) * 1061259268550000000000 ≤ (9504071411412782009549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9504071411412782009549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G000082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G000082P02AtanMagnitude = N3.frac (9504071411412782009549) (1061259268550000000000) := rfl
  have hInt8 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9504071411412782009549 : Int) * 1061259268550000000000 = (9504071411412782009549 : Int) * 1061259268550000000000 := rfl
  have hBridge11 : q11EdgeS003G000082P02AtanArgument = q11EdgeS003G000082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G000082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G000082P02AtanMagnitude = q11EdgeS003G000082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G000082P02AtanMagnitude = N3.frac (9504071411412782009549) (1061259268550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt5 : (1 : Int) * 1061259268550000000000 < (9504071411412782009549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8442812142862782009548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G000082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9504071411412782009549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9504071411412782009549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1061259268550000000000 * (9504071411412782009549 : Int) = (1061259268550000000000 : Int) * 1 * (9504071411412782009549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G000082P02AtanMagnitude) = N3.frac (1061259268550000000000) (9504071411412782009549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G000082P02AtanReduced = N3.frac (1061259268550000000000) (9504071411412782009549) := rfl
  have hInt14 : (9504071411412782009549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9504071411412782009549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1061259268550000000000 : Int) * 9504071411412782009549 = (1061259268550000000000 : Int) * 9504071411412782009549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G000082P02AtanMagnitude) = q11EdgeS003G000082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G000082P02AtanIndex_exact : atIdx q11EdgeS003G000082P02AtanReduced = q11EdgeS003G000082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G000082P02AtanReduced = N3.frac (1061259268550000000000) (9504071411412782009549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9504071411412782009549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9504071411412782009548 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1061259268550000000000 : Int) * 8 < (1 : Int) * 9504071411412782009549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1013997263012782009548 rfl
  have hBridge13 : q11EdgeS003G000082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G000082P02AtanIndex]
theorem q11EdgeS003G000082P02AtanRatio_exact : (q11EdgeS003G000082P02AtanReduced - (q11EdgeS003G000082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G000082P02AtanReduced * ((q11EdgeS003G000082P02AtanIndex : Rat) / 4)) = q11EdgeS003G000082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G000082P02AtanReduced = N3.frac (1061259268550000000000) (9504071411412782009549) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G000082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G000082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G000082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G000082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9504071411412782009549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9504071411412782009549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1061259268550000000000 : Int) * 1 - (0 : Int) * 9504071411412782009549) * (9504071411412782009549 : Int) = (1061259268550000000000 : Int) * 9504071411412782009549 * 1 := rfl
  have hBridge16 : (q11EdgeS003G000082P02AtanReduced - ((q11EdgeS003G000082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1061259268550000000000) (9504071411412782009549) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9504071411412782009549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1061259268550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9504071411412782009549 * 1 := rfl
  have hBridge22 : (q11EdgeS003G000082P02AtanReduced * ((q11EdgeS003G000082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G000082P02AtanReduced * ((q11EdgeS003G000082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9504071411412782009549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9504071411412782009549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1061259268550000000000 : Int) * 1 * (9504071411412782009549 : Int) = (1061259268550000000000 : Int) * 9504071411412782009549 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G000082P02AtanReduced - ((q11EdgeS003G000082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082P02AtanReduced * ((q11EdgeS003G000082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1061259268550000000000) (9504071411412782009549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G000082P02AtanRatio = N3.frac (1061259268550000000000) (9504071411412782009549) := rfl
  have hInt35 : (9504071411412782009549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9504071411412782009549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1061259268550000000000 : Int) * 9504071411412782009549 = (1061259268550000000000 : Int) * 9504071411412782009549 := rfl
  have hBridge38 : ((q11EdgeS003G000082P02AtanReduced - ((q11EdgeS003G000082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082P02AtanReduced * ((q11EdgeS003G000082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G000082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G000082P02AtanDown_exact : rdn q11EdgeS003G000082P02AtanRatio = q11EdgeS003G000082P02AtanDown := by
  have hBridge1 : q11EdgeS003G000082P02AtanRatio = N3.frac (1061259268550000000000) (9504071411412782009549) := rfl
  have hInt2 : 0 < (9504071411412782009549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (122775477513 : Int) * 9504071411412782009549 ≤ (1061259268550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1921434070645799228363 rfl
  have hInt4 : (1061259268550000000000 : Int) * 1099511627776 < ((122775477513 : Int)+1) * 9504071411412782009549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7582637340766982781185 rfl
  have hBridge5 : (rdn q11EdgeS003G000082P02AtanRatio) = N3.frac (122775477513) 1099511627776 := root129_rdn_cert (122775477513 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082P02AtanDown = N3.frac (122775477513) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (122775477513 : Int) * 1099511627776 = (122775477513 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G000082P02AtanRatio) = q11EdgeS003G000082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G000082P02AtanUp_exact : rup q11EdgeS003G000082P02AtanRatio = q11EdgeS003G000082P02AtanUp := by
  have hBridge1 : q11EdgeS003G000082P02AtanRatio = N3.frac (1061259268550000000000) (9504071411412782009549) := rfl
  have hInt2 : 0 < (9504071411412782009549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((122775477514 : Int)-1) * 9504071411412782009549 < (1061259268550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1921434070645799228362 rfl
  have hInt4 : (1061259268550000000000 : Int) * 1099511627776 ≤ (122775477514 : Int) * 9504071411412782009549 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7582637340766982781186 rfl
  have hBridge5 : (rup q11EdgeS003G000082P02AtanRatio) = N3.frac (122775477514) 1099511627776 := root129_rup_cert (122775477514 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082P02AtanUp = N3.frac (61387738757) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (122775477514 : Int) * 549755813888 = (61387738757 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G000082P02AtanRatio) = q11EdgeS003G000082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G000082P02AtanH0 : Rat := ((990064833160057212821115590136002336658407944798964255573284775789602342166785888850288715485629781423692606038603042579757 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G000082P02AtanH1 : Rat := ((816257023227037879265292234281221752053899999768239103342506836827666827582611823797461646804136361 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G000082P02AtanH2 : Rat := ((134847182305240070462385902202632427376713518914641914999033126493123564557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G000082P02AtanH3 : Rat := ((15922199569673233836296976375769507006902902390631 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G000082P02AtanH4 : Rat := ((13162519654854014403781415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G000082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082P02AtanP1 : Rat := ((15073817878545168665169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G000082P02AtanP2 : Rat := ((227219985435547969227396945056246149233798561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G000082P02AtanP3 : Rat := ((3425072678821135811426147225257195600649910897456159891599803021809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G000082P02AtanP4 : Rat := ((51628921781330631258961224387561664574237513793500338808068614337223028450644945125670721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G000082P02AtanP5 : Rat := ((778244964197431746471998081830096656955477575841349787424889694663263622097821748516350085882269197923395816849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G000082P02AtanP6 : Rat := ((11731122855206991349960378172874341565391153159868106326821142487318713393291816749443203434060141021358739548805491790609207729632481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G000082P02AtanH6_exact : hsum (-q11EdgeS003G000082P02AtanDown ^ 2) 6 0 = q11EdgeS003G000082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G000082P02AtanDown = N3.frac (122775477513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122775477513 : Int) * (122775477513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15073817878545168665169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanDown) = N3.frac (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P02AtanDown ^ 2) = (q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanDown) := pow_two q11EdgeS003G000082P02AtanDown
  have hBridge8 : (q11EdgeS003G000082P02AtanDown ^ 2) = N3.frac (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P02AtanDown ^ 2)) = N3.frac (-15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G000082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G000082P02AtanH5_exact : hsum (-q11EdgeS003G000082P02AtanDown ^ 2) 5 1 = q11EdgeS003G000082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G000082P02AtanDown = N3.frac (122775477513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122775477513 : Int) * (122775477513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15073817878545168665169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanDown) = N3.frac (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P02AtanDown ^ 2) = (q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanDown) := pow_two q11EdgeS003G000082P02AtanDown
  have hBridge8 : (q11EdgeS003G000082P02AtanDown ^ 2) = N3.frac (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P02AtanDown ^ 2)) = N3.frac (-15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15073817878545168665169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P02AtanDown ^ 2)) * q11EdgeS003G000082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082P02AtanDown ^ 2)) * q11EdgeS003G000082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082P02AtanDown ^ 2)) * q11EdgeS003G000082P02AtanH6)) = q11EdgeS003G000082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P02AtanDown ^ 2) 5 0 q11EdgeS003G000082P02AtanH6 q11EdgeS003G000082P02AtanH5 q11EdgeS003G000082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_696061a577e9899e : q11EdgeS003G000082P02AtanH4 = N3.frac (13162519654854014403781415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G000082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P02AtanH4_exact : hsum (-q11EdgeS003G000082P02AtanDown ^ 2) 4 2 = q11EdgeS003G000082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G000082P02AtanDown = N3.frac (122775477513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122775477513 : Int) * (122775477513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15073817878545168665169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanDown) = N3.frac (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P02AtanDown ^ 2) = (q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanDown) := pow_two q11EdgeS003G000082P02AtanDown
  have hBridge8 : (q11EdgeS003G000082P02AtanDown ^ 2) = N3.frac (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P02AtanDown ^ 2)) = N3.frac (-15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P02AtanH4 = N3.frac (13162519654854014403781415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_696061a577e9899e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15073817878545168665169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15073817878545168665169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P02AtanDown ^ 2)) * q11EdgeS003G000082P02AtanH5) = N3.frac (-15073817878545168665169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15073817878545168665169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13162519654854014403781415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082P02AtanDown ^ 2)) * q11EdgeS003G000082P02AtanH5)) = N3.frac (13162519654854014403781415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13162519654854014403781415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13162519654854014403781415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082P02AtanDown ^ 2)) * q11EdgeS003G000082P02AtanH5)) = q11EdgeS003G000082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P02AtanDown ^ 2) 4 1 q11EdgeS003G000082P02AtanH5 q11EdgeS003G000082P02AtanH4 q11EdgeS003G000082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b42069f3b751b997 : q11EdgeS003G000082P02AtanH3 = N3.frac (15922199569673233836296976375769507006902902390631) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G000082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P02AtanH3_exact : hsum (-q11EdgeS003G000082P02AtanDown ^ 2) 3 3 = q11EdgeS003G000082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G000082P02AtanDown = N3.frac (122775477513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122775477513 : Int) * (122775477513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15073817878545168665169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanDown) = N3.frac (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P02AtanDown ^ 2) = (q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanDown) := pow_two q11EdgeS003G000082P02AtanDown
  have hBridge8 : (q11EdgeS003G000082P02AtanDown ^ 2) = N3.frac (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P02AtanDown ^ 2)) = N3.frac (-15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P02AtanH3 = N3.frac (15922199569673233836296976375769507006902902390631) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b42069f3b751b997
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P02AtanH4 = N3.frac (13162519654854014403781415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_696061a577e9899e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15073817878545168665169 : Int) * (13162519654854014403781415 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-22045491566671180563365254872800887044622226015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P02AtanDown ^ 2)) * q11EdgeS003G000082P02AtanH4) = N3.frac (-22045491566671180563365254872800887044622226015) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-22045491566671180563365254872800887044622226015 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15922199569673233836296976375769507006902902390631 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082P02AtanDown ^ 2)) * q11EdgeS003G000082P02AtanH4)) = N3.frac (15922199569673233836296976375769507006902902390631) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15922199569673233836296976375769507006902902390631 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15922199569673233836296976375769507006902902390631 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082P02AtanDown ^ 2)) * q11EdgeS003G000082P02AtanH4)) = q11EdgeS003G000082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P02AtanDown ^ 2) 3 2 q11EdgeS003G000082P02AtanH4 q11EdgeS003G000082P02AtanH3 q11EdgeS003G000082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fc6736fed9896afa : q11EdgeS003G000082P02AtanH2 = N3.frac (134847182305240070462385902202632427376713518914641914999033126493123564557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G000082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P02AtanH2_exact : hsum (-q11EdgeS003G000082P02AtanDown ^ 2) 2 4 = q11EdgeS003G000082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G000082P02AtanDown = N3.frac (122775477513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122775477513 : Int) * (122775477513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15073817878545168665169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanDown) = N3.frac (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P02AtanDown ^ 2) = (q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanDown) := pow_two q11EdgeS003G000082P02AtanDown
  have hBridge8 : (q11EdgeS003G000082P02AtanDown ^ 2) = N3.frac (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P02AtanDown ^ 2)) = N3.frac (-15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P02AtanH2 = N3.frac (134847182305240070462385902202632427376713518914641914999033126493123564557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fc6736fed9896afa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P02AtanH3 = N3.frac (15922199569673233836296976375769507006902902390631) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b42069f3b751b997
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-15073817878545168665169 : Int) * (15922199569673233836296976375769507006902902390631 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-240008336539104583105601070914459668400548228956148955266110201281631639 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P02AtanDown ^ 2)) * q11EdgeS003G000082P02AtanH3) = N3.frac (-240008336539104583105601070914459668400548228956148955266110201281631639) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-240008336539104583105601070914459668400548228956148955266110201281631639 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134847182305240070462385902202632427376713518914641914999033126493123564557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082P02AtanDown ^ 2)) * q11EdgeS003G000082P02AtanH3)) = N3.frac (134847182305240070462385902202632427376713518914641914999033126493123564557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134847182305240070462385902202632427376713518914641914999033126493123564557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134847182305240070462385902202632427376713518914641914999033126493123564557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082P02AtanDown ^ 2)) * q11EdgeS003G000082P02AtanH3)) = q11EdgeS003G000082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P02AtanDown ^ 2) 2 3 q11EdgeS003G000082P02AtanH3 q11EdgeS003G000082P02AtanH2 q11EdgeS003G000082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8a3db1a69bf2c4fb : q11EdgeS003G000082P02AtanH1 = N3.frac (816257023227037879265292234281221752053899999768239103342506836827666827582611823797461646804136361) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G000082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P02AtanH1_exact : hsum (-q11EdgeS003G000082P02AtanDown ^ 2) 1 5 = q11EdgeS003G000082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G000082P02AtanDown = N3.frac (122775477513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122775477513 : Int) * (122775477513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15073817878545168665169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanDown) = N3.frac (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P02AtanDown ^ 2) = (q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanDown) := pow_two q11EdgeS003G000082P02AtanDown
  have hBridge8 : (q11EdgeS003G000082P02AtanDown ^ 2) = N3.frac (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P02AtanDown ^ 2)) = N3.frac (-15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P02AtanH1 = N3.frac (816257023227037879265292234281221752053899999768239103342506836827666827582611823797461646804136361) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8a3db1a69bf2c4fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P02AtanH2 = N3.frac (134847182305240070462385902202632427376713518914641914999033126493123564557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fc6736fed9896afa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-15073817878545168665169 : Int) * (134847182305240070462385902202632427376713518914641914999033126493123564557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-2032661867504167485597040864685270689380413779690737695701394061295922280978262653792918888815133 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P02AtanDown ^ 2)) * q11EdgeS003G000082P02AtanH2) = N3.frac (-2032661867504167485597040864685270689380413779690737695701394061295922280978262653792918888815133) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-2032661867504167485597040864685270689380413779690737695701394061295922280978262653792918888815133 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (816257023227037879265292234281221752053899999768239103342506836827666827582611823797461646804136361 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082P02AtanDown ^ 2)) * q11EdgeS003G000082P02AtanH2)) = N3.frac (816257023227037879265292234281221752053899999768239103342506836827666827582611823797461646804136361) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (816257023227037879265292234281221752053899999768239103342506836827666827582611823797461646804136361 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (816257023227037879265292234281221752053899999768239103342506836827666827582611823797461646804136361 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082P02AtanDown ^ 2)) * q11EdgeS003G000082P02AtanH2)) = q11EdgeS003G000082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P02AtanDown ^ 2) 1 4 q11EdgeS003G000082P02AtanH2 q11EdgeS003G000082P02AtanH1 q11EdgeS003G000082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e1180b030295069e : q11EdgeS003G000082P02AtanH0 = N3.frac (990064833160057212821115590136002336658407944798964255573284775789602342166785888850288715485629781423692606038603042579757) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G000082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P02AtanH0_exact : hsum (-q11EdgeS003G000082P02AtanDown ^ 2) 0 6 = q11EdgeS003G000082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G000082P02AtanDown = N3.frac (122775477513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122775477513 : Int) * (122775477513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15073817878545168665169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanDown) = N3.frac (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P02AtanDown ^ 2) = (q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanDown) := pow_two q11EdgeS003G000082P02AtanDown
  have hBridge8 : (q11EdgeS003G000082P02AtanDown ^ 2) = N3.frac (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P02AtanDown ^ 2)) = N3.frac (-15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P02AtanH0 = N3.frac (990064833160057212821115590136002336658407944798964255573284775789602342166785888850288715485629781423692606038603042579757) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e1180b030295069e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P02AtanH1 = N3.frac (816257023227037879265292234281221752053899999768239103342506836827666827582611823797461646804136361) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8a3db1a69bf2c4fb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-15073817878545168665169 : Int) * (816257023227037879265292234281221752053899999768239103342506836827666827582611823797461646804136361 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-4101369903402594196413291085157234958528785440286796866519076478546992309697971082124745527223283679130115170904742370003 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P02AtanDown ^ 2)) * q11EdgeS003G000082P02AtanH1) = N3.frac (-4101369903402594196413291085157234958528785440286796866519076478546992309697971082124745527223283679130115170904742370003) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-4101369903402594196413291085157234958528785440286796866519076478546992309697971082124745527223283679130115170904742370003 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990064833160057212821115590136002336658407944798964255573284775789602342166785888850288715485629781423692606038603042579757 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082P02AtanDown ^ 2)) * q11EdgeS003G000082P02AtanH1)) = N3.frac (990064833160057212821115590136002336658407944798964255573284775789602342166785888850288715485629781423692606038603042579757) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990064833160057212821115590136002336658407944798964255573284775789602342166785888850288715485629781423692606038603042579757 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990064833160057212821115590136002336658407944798964255573284775789602342166785888850288715485629781423692606038603042579757 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082P02AtanDown ^ 2)) * q11EdgeS003G000082P02AtanH1)) = q11EdgeS003G000082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P02AtanDown ^ 2) 0 5 q11EdgeS003G000082P02AtanH1 q11EdgeS003G000082P02AtanH0 q11EdgeS003G000082P02AtanH1_exact hBridge33
theorem q11EdgeS003G000082P02AtanP0_exact : (q11EdgeS003G000082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G000082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G000082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4503faffc66471fd : q11EdgeS003G000082P02AtanP1 = N3.frac (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G000082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P02AtanP1_exact : (q11EdgeS003G000082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G000082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G000082P02AtanP1 = N3.frac (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4503faffc66471fd
  have hBridge2 : q11EdgeS003G000082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082P02AtanDown = N3.frac (122775477513) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (122775477513 : Int) * (122775477513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15073817878545168665169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanDown) = N3.frac (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P02AtanDown ^ 2) = (q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanDown) := pow_two q11EdgeS003G000082P02AtanDown
  have hBridge10 : (q11EdgeS003G000082P02AtanDown ^ 2) = N3.frac (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15073817878545168665169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15073817878545168665169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P02AtanP0 * (q11EdgeS003G000082P02AtanDown ^ 2)) = N3.frac (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15073817878545168665169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15073817878545168665169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P02AtanP0 * (q11EdgeS003G000082P02AtanDown ^ 2)) = q11EdgeS003G000082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P02AtanDown ^ 2) 0 q11EdgeS003G000082P02AtanP0 q11EdgeS003G000082P02AtanP1 q11EdgeS003G000082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5bf6fddc9e988276 : q11EdgeS003G000082P02AtanP2 = N3.frac (227219985435547969227396945056246149233798561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G000082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P02AtanP2_exact : (q11EdgeS003G000082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G000082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G000082P02AtanP2 = N3.frac (227219985435547969227396945056246149233798561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5bf6fddc9e988276
  have hBridge2 : q11EdgeS003G000082P02AtanP1 = N3.frac (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4503faffc66471fd
  have hBridge3 : q11EdgeS003G000082P02AtanDown = N3.frac (122775477513) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (122775477513 : Int) * (122775477513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15073817878545168665169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanDown) = N3.frac (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P02AtanDown ^ 2) = (q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanDown) := pow_two q11EdgeS003G000082P02AtanDown
  have hBridge10 : (q11EdgeS003G000082P02AtanDown ^ 2) = N3.frac (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15073817878545168665169 : Int) * (15073817878545168665169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (227219985435547969227396945056246149233798561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P02AtanP1 * (q11EdgeS003G000082P02AtanDown ^ 2)) = N3.frac (227219985435547969227396945056246149233798561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (227219985435547969227396945056246149233798561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (227219985435547969227396945056246149233798561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P02AtanP1 * (q11EdgeS003G000082P02AtanDown ^ 2)) = q11EdgeS003G000082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P02AtanDown ^ 2) 1 q11EdgeS003G000082P02AtanP1 q11EdgeS003G000082P02AtanP2 q11EdgeS003G000082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9da43dc478c0e7ff : q11EdgeS003G000082P02AtanP3 = N3.frac (3425072678821135811426147225257195600649910897456159891599803021809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G000082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P02AtanP3_exact : (q11EdgeS003G000082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G000082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G000082P02AtanP3 = N3.frac (3425072678821135811426147225257195600649910897456159891599803021809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9da43dc478c0e7ff
  have hBridge2 : q11EdgeS003G000082P02AtanP2 = N3.frac (227219985435547969227396945056246149233798561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5bf6fddc9e988276
  have hBridge3 : q11EdgeS003G000082P02AtanDown = N3.frac (122775477513) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (122775477513 : Int) * (122775477513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15073817878545168665169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanDown) = N3.frac (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P02AtanDown ^ 2) = (q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanDown) := pow_two q11EdgeS003G000082P02AtanDown
  have hBridge10 : (q11EdgeS003G000082P02AtanDown ^ 2) = N3.frac (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (227219985435547969227396945056246149233798561 : Int) * (15073817878545168665169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3425072678821135811426147225257195600649910897456159891599803021809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P02AtanP2 * (q11EdgeS003G000082P02AtanDown ^ 2)) = N3.frac (3425072678821135811426147225257195600649910897456159891599803021809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3425072678821135811426147225257195600649910897456159891599803021809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3425072678821135811426147225257195600649910897456159891599803021809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P02AtanP2 * (q11EdgeS003G000082P02AtanDown ^ 2)) = q11EdgeS003G000082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P02AtanDown ^ 2) 2 q11EdgeS003G000082P02AtanP2 q11EdgeS003G000082P02AtanP3 q11EdgeS003G000082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f74977f5d7731bb7 : q11EdgeS003G000082P02AtanP4 = N3.frac (51628921781330631258961224387561664574237513793500338808068614337223028450644945125670721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G000082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P02AtanP4_exact : (q11EdgeS003G000082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G000082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G000082P02AtanP4 = N3.frac (51628921781330631258961224387561664574237513793500338808068614337223028450644945125670721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f74977f5d7731bb7
  have hBridge2 : q11EdgeS003G000082P02AtanP3 = N3.frac (3425072678821135811426147225257195600649910897456159891599803021809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9da43dc478c0e7ff
  have hBridge3 : q11EdgeS003G000082P02AtanDown = N3.frac (122775477513) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (122775477513 : Int) * (122775477513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15073817878545168665169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanDown) = N3.frac (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P02AtanDown ^ 2) = (q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanDown) := pow_two q11EdgeS003G000082P02AtanDown
  have hBridge10 : (q11EdgeS003G000082P02AtanDown ^ 2) = N3.frac (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3425072678821135811426147225257195600649910897456159891599803021809 : Int) * (15073817878545168665169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (51628921781330631258961224387561664574237513793500338808068614337223028450644945125670721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P02AtanP3 * (q11EdgeS003G000082P02AtanDown ^ 2)) = N3.frac (51628921781330631258961224387561664574237513793500338808068614337223028450644945125670721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51628921781330631258961224387561664574237513793500338808068614337223028450644945125670721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (51628921781330631258961224387561664574237513793500338808068614337223028450644945125670721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P02AtanP3 * (q11EdgeS003G000082P02AtanDown ^ 2)) = q11EdgeS003G000082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P02AtanDown ^ 2) 3 q11EdgeS003G000082P02AtanP3 q11EdgeS003G000082P02AtanP4 q11EdgeS003G000082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1927c42f8cb3fc5a : q11EdgeS003G000082P02AtanP5 = N3.frac (778244964197431746471998081830096656955477575841349787424889694663263622097821748516350085882269197923395816849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G000082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P02AtanP5_exact : (q11EdgeS003G000082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G000082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G000082P02AtanP5 = N3.frac (778244964197431746471998081830096656955477575841349787424889694663263622097821748516350085882269197923395816849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1927c42f8cb3fc5a
  have hBridge2 : q11EdgeS003G000082P02AtanP4 = N3.frac (51628921781330631258961224387561664574237513793500338808068614337223028450644945125670721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f74977f5d7731bb7
  have hBridge3 : q11EdgeS003G000082P02AtanDown = N3.frac (122775477513) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (122775477513 : Int) * (122775477513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15073817878545168665169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanDown) = N3.frac (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P02AtanDown ^ 2) = (q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanDown) := pow_two q11EdgeS003G000082P02AtanDown
  have hBridge10 : (q11EdgeS003G000082P02AtanDown ^ 2) = N3.frac (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51628921781330631258961224387561664574237513793500338808068614337223028450644945125670721 : Int) * (15073817878545168665169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (778244964197431746471998081830096656955477575841349787424889694663263622097821748516350085882269197923395816849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P02AtanP4 * (q11EdgeS003G000082P02AtanDown ^ 2)) = N3.frac (778244964197431746471998081830096656955477575841349787424889694663263622097821748516350085882269197923395816849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (778244964197431746471998081830096656955477575841349787424889694663263622097821748516350085882269197923395816849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (778244964197431746471998081830096656955477575841349787424889694663263622097821748516350085882269197923395816849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P02AtanP4 * (q11EdgeS003G000082P02AtanDown ^ 2)) = q11EdgeS003G000082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P02AtanDown ^ 2) 4 q11EdgeS003G000082P02AtanP4 q11EdgeS003G000082P02AtanP5 q11EdgeS003G000082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_675b5e250fa13032 : q11EdgeS003G000082P02AtanP6 = N3.frac (11731122855206991349960378172874341565391153159868106326821142487318713393291816749443203434060141021358739548805491790609207729632481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G000082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P02AtanP6_exact : (q11EdgeS003G000082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G000082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G000082P02AtanP6 = N3.frac (11731122855206991349960378172874341565391153159868106326821142487318713393291816749443203434060141021358739548805491790609207729632481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_675b5e250fa13032
  have hBridge2 : q11EdgeS003G000082P02AtanP5 = N3.frac (778244964197431746471998081830096656955477575841349787424889694663263622097821748516350085882269197923395816849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1927c42f8cb3fc5a
  have hBridge3 : q11EdgeS003G000082P02AtanDown = N3.frac (122775477513) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (122775477513 : Int) * (122775477513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15073817878545168665169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanDown) = N3.frac (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P02AtanDown ^ 2) = (q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanDown) := pow_two q11EdgeS003G000082P02AtanDown
  have hBridge10 : (q11EdgeS003G000082P02AtanDown ^ 2) = N3.frac (15073817878545168665169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (778244964197431746471998081830096656955477575841349787424889694663263622097821748516350085882269197923395816849 : Int) * (15073817878545168665169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11731122855206991349960378172874341565391153159868106326821142487318713393291816749443203434060141021358739548805491790609207729632481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P02AtanP5 * (q11EdgeS003G000082P02AtanDown ^ 2)) = N3.frac (11731122855206991349960378172874341565391153159868106326821142487318713393291816749443203434060141021358739548805491790609207729632481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11731122855206991349960378172874341565391153159868106326821142487318713393291816749443203434060141021358739548805491790609207729632481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11731122855206991349960378172874341565391153159868106326821142487318713393291816749443203434060141021358739548805491790609207729632481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P02AtanP5 * (q11EdgeS003G000082P02AtanDown ^ 2)) = q11EdgeS003G000082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P02AtanDown ^ 2) 5 q11EdgeS003G000082P02AtanP5 q11EdgeS003G000082P02AtanP6 q11EdgeS003G000082P02AtanP5_exact hBridge19
def q11EdgeS003G000082P02AtanSeries : QI := ⟨((146951803288579742113995448304460173305665579254397708561116198994330818627246167045552020413352239096066614794736583229753538906817109294753501366227214017331 : Rat) / (385 * 2 ^ 520)), ((146951803289866925039862490995658590805392073398039072639330517864213777295189094475735267666077287653395031059105287972138272930937903850305318403006506720461 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS003G000082P02AtanShifted : QI := ⟨((146951803288579742113995448304460173305665579254397708561116198994330818627246167045552020413352239096066614794736583229753538906817109294753501366227214017331 : Rat) / (385 * 2 ^ 520)), ((146951803289866925039862490995658590805392073398039072639330517864213777295189094475735267666077287653395031059105287972138272930937903850305318403006506720461 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS003G000082P02AtanPositive : QI := ⟨((36789207350528343731932264160553015260533633898130933113560427448829854672933505644707995942143909444446680731008795285103109500816427649188289511087323074733383868605548071 : Rat) / (7343292236328125 * 2 ^ 520)), ((36789207350552894797996610673139115444981810733434377118569814471730834480300546250437086300243757095117616932457337970641408712773121200850973893530350952022194646312270297 : Rat) / (7343292236328125 * 2 ^ 520))⟩
def q11EdgeS003G000082P02AtanValue : QI := ⟨((1604839851145 : Rat) / 1099511627776), ((1604839851147 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_cd20a2e838ff6165 : q11EdgeS003G000082P02AtanSeries.lo = N3.frac (146951803288579742113995448304460173305665579254397708561116198994330818627246167045552020413352239096066614794736583229753538906817109294753501366227214017331) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4e5dea37367a0326 : q11EdgeS003G000082P02AtanSeries.hi = N3.frac (146951803289866925039862490995658590805392073398039072639330517864213777295189094475735267666077287653395031059105287972138272930937903850305318403006506720461) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P02AtanSeries_exact : atser q11EdgeS003G000082P02AtanRatio = q11EdgeS003G000082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G000082P02AtanRatio q11EdgeS003G000082P02AtanDown q11EdgeS003G000082P02AtanUp q11EdgeS003G000082P02AtanH0 q11EdgeS003G000082P02AtanP6 q11EdgeS003G000082P02AtanSeries
    q11EdgeS003G000082P02AtanDown_exact q11EdgeS003G000082P02AtanUp_exact q11EdgeS003G000082P02AtanH0_exact q11EdgeS003G000082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P02AtanDown = N3.frac (122775477513) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G000082P02AtanUp = N3.frac (61387738757) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G000082P02AtanH0 = N3.frac (990064833160057212821115590136002336658407944798964255573284775789602342166785888850288715485629781423692606038603042579757) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e1180b030295069e
  have hBridge7 : q11EdgeS003G000082P02AtanP6 = N3.frac (11731122855206991349960378172874341565391153159868106326821142487318713393291816749443203434060141021358739548805491790609207729632481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_675b5e250fa13032
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (122775477513 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122775477513 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G000082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (122775477513 : Int) * (990064833160057212821115590136002336658407944798964255573284775789602342166785888850288715485629781423692606038603042579757 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (121555682660054701062512332428316479496119820189045781265828609913501569179910352592024339611663594103827676678116875864184337062504341 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanH0) = N3.frac (121555682660054701062512332428316479496119820189045781265828609913501569179910352592024339611663594103827676678116875864184337062504341) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (122775477513 : Int) * (11731122855206991349960378172874341565391153159868106326821142487318713393291816749443203434060141021358739548805491790609207729632481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1440294210311706321447445923804709749436362743828525582374522208224767583882191372368180778489135222257438780180392423348846888180238454769899753 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanP6) = N3.frac (1440294210311706321447445923804709749436362743828525582374522208224767583882191372368180778489135222257438780180392423348846888180238454769899753) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1440294210311706321447445923804709749436362743828525582374522208224767583882191372368180778489135222257438780180392423348846888180238454769899753 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (110791862331669717034418917215746903802797134140655814028809400632674429529399336336013906037625786327495290783107109488372837552326034982299981 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanP6) / (13 : Rat)) = N3.frac (110791862331669717034418917215746903802797134140655814028809400632674429529399336336013906037625786327495290783107109488372837552326034982299981) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((121555682660054701062512332428316479496119820189045781265828609913501569179910352592024339611663594103827676678116875864184337062504341 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (110791862331669717034418917215746903802797134140655814028809400632674429529399336336013906037625786327495290783107109488372837552326034982299981 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (146951803288579742113995448304460173305665579254397708561116198994330818627246167045552020413352239096066614794736583229753538906817109294753501366227214017331 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanH0) - ((q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanP6) / (13 : Rat))) = N3.frac (146951803288579742113995448304460173305665579254397708561116198994330818627246167045552020413352239096066614794736583229753538906817109294753501366227214017331) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((121555682660054701062512332428316479496119820189045781265828609913501569179910352592024339611663594103827676678116875864184337062504341 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (110791862331669717034418917215746903802797134140655814028809400632674429529399336336013906037625786327495290783107109488372837552326034982299981 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (146951803288665051847990833986576675871921704370325862354404503971133001865733326356289657902330969803715586650208754603656531381123156379668792413163585002701 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanH0) + ((q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanP6) / (13 : Rat))) = N3.frac (146951803288665051847990833986576675871921704370325862354404503971133001865733326356289657902330969803715586650208754603656531381123156379668792413163585002701) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((61387738757 : Int) * 1099511627776 - (122775477513 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G000082P02AtanUp - q11EdgeS003G000082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((146951803288665051847990833986576675871921704370325862354404503971133001865733326356289657902330969803715586650208754603656531381123156379668792413163585002701 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 520 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (146951803289866925039862490995658590805392073398039072639330517864213777295189094475735267666077287653395031059105287972138272930937903850305318403006506720461 : Int) * ((385 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanH0) + ((q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G000082P02AtanUp - q11EdgeS003G000082P02AtanDown)) = N3.frac (146951803289866925039862490995658590805392073398039072639330517864213777295189094475735267666077287653395031059105287972138272930937903850305318403006506720461) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G000082P02AtanSeries.lo = N3.frac (146951803288579742113995448304460173305665579254397708561116198994330818627246167045552020413352239096066614794736583229753538906817109294753501366227214017331) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd20a2e838ff6165
  have hBridge52 : q11EdgeS003G000082P02AtanSeries.hi = N3.frac (146951803289866925039862490995658590805392073398039072639330517864213777295189094475735267666077287653395031059105287972138272930937903850305318403006506720461) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e5dea37367a0326
  have hInt53 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (146951803288579742113995448304460173305665579254397708561116198994330818627246167045552020413352239096066614794736583229753538906817109294753501366227214017331 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (146951803288579742113995448304460173305665579254397708561116198994330818627246167045552020413352239096066614794736583229753538906817109294753501366227214017331 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanH0) - ((q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanP6) / (13 : Rat))) = q11EdgeS003G000082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (146951803289866925039862490995658590805392073398039072639330517864213777295189094475735267666077287653395031059105287972138272930937903850305318403006506720461 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (146951803289866925039862490995658590805392073398039072639330517864213777295189094475735267666077287653395031059105287972138272930937903850305318403006506720461 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanH0) + ((q11EdgeS003G000082P02AtanDown * q11EdgeS003G000082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G000082P02AtanUp - q11EdgeS003G000082P02AtanDown)) = q11EdgeS003G000082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_667eaddd4716082f : q11EdgeS003G000082P02AtanShifted.lo = N3.frac (146951803288579742113995448304460173305665579254397708561116198994330818627246167045552020413352239096066614794736583229753538906817109294753501366227214017331) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_18cf58e0d7d35b54 : q11EdgeS003G000082P02AtanShifted.hi = N3.frac (146951803289866925039862490995658590805392073398039072639330517864213777295189094475735267666077287653395031059105287972138272930937903850305318403006506720461) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P02AtanShifted_exact : atanS q11EdgeS003G000082P02AtanReduced = q11EdgeS003G000082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G000082P02AtanReduced q11EdgeS003G000082P02AtanRatio q11EdgeS003G000082P02AtanIndex q11EdgeS003G000082P02AtanSeries q11EdgeS003G000082P02AtanShifted
    q11EdgeS003G000082P02AtanIndex_exact q11EdgeS003G000082P02AtanRatio_exact q11EdgeS003G000082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P02AtanSeries.lo = N3.frac (146951803288579742113995448304460173305665579254397708561116198994330818627246167045552020413352239096066614794736583229753538906817109294753501366227214017331) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd20a2e838ff6165
  have hBridge5 : q11EdgeS003G000082P02AtanSeries.hi = N3.frac (146951803289866925039862490995658590805392073398039072639330517864213777295189094475735267666077287653395031059105287972138272930937903850305318403006506720461) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e5dea37367a0326
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (146951803288579742113995448304460173305665579254397708561116198994330818627246167045552020413352239096066614794736583229753538906817109294753501366227214017331 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (146951803288579742113995448304460173305665579254397708561116198994330818627246167045552020413352239096066614794736583229753538906817109294753501366227214017331 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G000082P02AtanSeries.lo) = N3.frac (146951803288579742113995448304460173305665579254397708561116198994330818627246167045552020413352239096066614794736583229753538906817109294753501366227214017331) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (146951803289866925039862490995658590805392073398039072639330517864213777295189094475735267666077287653395031059105287972138272930937903850305318403006506720461 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (146951803289866925039862490995658590805392073398039072639330517864213777295189094475735267666077287653395031059105287972138272930937903850305318403006506720461 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G000082P02AtanSeries.hi) = N3.frac (146951803289866925039862490995658590805392073398039072639330517864213777295189094475735267666077287653395031059105287972138272930937903850305318403006506720461) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G000082P02AtanShifted.lo = N3.frac (146951803288579742113995448304460173305665579254397708561116198994330818627246167045552020413352239096066614794736583229753538906817109294753501366227214017331) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_667eaddd4716082f
  have hBridge17 : q11EdgeS003G000082P02AtanShifted.hi = N3.frac (146951803289866925039862490995658590805392073398039072639330517864213777295189094475735267666077287653395031059105287972138272930937903850305318403006506720461) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18cf58e0d7d35b54
  have hInt18 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (146951803288579742113995448304460173305665579254397708561116198994330818627246167045552020413352239096066614794736583229753538906817109294753501366227214017331 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (146951803288579742113995448304460173305665579254397708561116198994330818627246167045552020413352239096066614794736583229753538906817109294753501366227214017331 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G000082P02AtanSeries.lo) = q11EdgeS003G000082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (146951803289866925039862490995658590805392073398039072639330517864213777295189094475735267666077287653395031059105287972138272930937903850305318403006506720461 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (146951803289866925039862490995658590805392073398039072639330517864213777295189094475735267666077287653395031059105287972138272930937903850305318403006506720461 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G000082P02AtanSeries.hi) = q11EdgeS003G000082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G000082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_186d4226fae8b44c : q11EdgeS003G000082P02AtanPositive.lo = N3.frac (36789207350528343731932264160553015260533633898130933113560427448829854672933505644707995942143909444446680731008795285103109500816427649188289511087323074733383868605548071) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_16098466e48b2b58 : q11EdgeS003G000082P02AtanPositive.hi = N3.frac (36789207350552894797996610673139115444981810733434377118569814471730834480300546250437086300243757095117616932457337970641408712773121200850973893530350952022194646312270297) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P02AtanPositive_exact : atanP q11EdgeS003G000082P02AtanMagnitude = q11EdgeS003G000082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G000082P02AtanMagnitude q11EdgeS003G000082P02AtanReduced q11EdgeS003G000082P02AtanShifted q11EdgeS003G000082P02AtanPositive
    q11EdgeS003G000082P02AtanReduced_exact q11EdgeS003G000082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P02AtanMagnitude = N3.frac (9504071411412782009549) (1061259268550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt7 : (1 : Int) * 1061259268550000000000 < (9504071411412782009549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8442812142862782009548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G000082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G000082P02AtanShifted.lo = N3.frac (146951803288579742113995448304460173305665579254397708561116198994330818627246167045552020413352239096066614794736583229753538906817109294753501366227214017331) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_667eaddd4716082f
  have hBridge24 : q11EdgeS003G000082P02AtanShifted.hi = N3.frac (146951803289866925039862490995658590805392073398039072639330517864213777295189094475735267666077287653395031059105287972138272930937903850305318403006506720461) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18cf58e0d7d35b54
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (146951803289866925039862490995658590805392073398039072639330517864213777295189094475735267666077287653395031059105287972138272930937903850305318403006506720461 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (36789207350528343731932264160553015260533633898130933113560427448829854672933505644707995942143909444446680731008795285103109500816427649188289511087323074733383868605548071 : Int) * 100000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082P02AtanShifted.hi) = N3.frac (36789207350528343731932264160553015260533633898130933113560427448829854672933505644707995942143909444446680731008795285103109500816427649188289511087323074733383868605548071) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (146951803288579742113995448304460173305665579254397708561116198994330818627246167045552020413352239096066614794736583229753538906817109294753501366227214017331 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (36789207350552894797996610673139115444981810733434377118569814471730834480300546250437086300243757095117616932457337970641408712773121200850973893530350952022194646312270297 : Int) * 200000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082P02AtanShifted.lo) = N3.frac (36789207350552894797996610673139115444981810733434377118569814471730834480300546250437086300243757095117616932457337970641408712773121200850973893530350952022194646312270297) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G000082P02AtanPositive.lo = N3.frac (36789207350528343731932264160553015260533633898130933113560427448829854672933505644707995942143909444446680731008795285103109500816427649188289511087323074733383868605548071) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_186d4226fae8b44c
  have hBridge46 : q11EdgeS003G000082P02AtanPositive.hi = N3.frac (36789207350552894797996610673139115444981810733434377118569814471730834480300546250437086300243757095117616932457337970641408712773121200850973893530350952022194646312270297) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16098466e48b2b58
  have hInt47 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (36789207350528343731932264160553015260533633898130933113560427448829854672933505644707995942143909444446680731008795285103109500816427649188289511087323074733383868605548071 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (36789207350528343731932264160553015260533633898130933113560427448829854672933505644707995942143909444446680731008795285103109500816427649188289511087323074733383868605548071 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082P02AtanShifted.hi) = q11EdgeS003G000082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (36789207350552894797996610673139115444981810733434377118569814471730834480300546250437086300243757095117616932457337970641408712773121200850973893530350952022194646312270297 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (36789207350552894797996610673139115444981810733434377118569814471730834480300546250437086300243757095117616932457337970641408712773121200850973893530350952022194646312270297 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082P02AtanShifted.lo) = q11EdgeS003G000082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G000082P02AtanValue_exact : atanI q11EdgeS003G000082P02AtanArgument = q11EdgeS003G000082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G000082P02AtanArgument q11EdgeS003G000082P02AtanMagnitude q11EdgeS003G000082P02AtanPositive q11EdgeS003G000082P02AtanValue
    q11EdgeS003G000082P02AtanMagnitude_exact q11EdgeS003G000082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P02AtanArgument = N3.frac (9504071411412782009549) (1061259268550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt7 : (0 : Int) * 1061259268550000000000 ≤ (9504071411412782009549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9504071411412782009549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G000082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082P02AtanPositive.lo = N3.frac (36789207350528343731932264160553015260533633898130933113560427448829854672933505644707995942143909444446680731008795285103109500816427649188289511087323074733383868605548071) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_186d4226fae8b44c
  have hBridge10 : q11EdgeS003G000082P02AtanPositive.hi = N3.frac (36789207350552894797996610673139115444981810733434377118569814471730834480300546250437086300243757095117616932457337970641408712773121200850973893530350952022194646312270297) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16098466e48b2b58
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1604839851145 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) ≤ (36789207350528343731932264160553015260533633898130933113560427448829854672933505644707995942143909444446680731008795285103109500816427649188289511087323074733383868605548071 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18966002075466806668292370736957599411441867461143622272781176087610184346993368342117447708254088549375835657794471472748434435860786725235011048054690579146262809826820096 rfl
  have hInt13 : (36789207350528343731932264160553015260533633898130933113560427448829854672933505644707995942143909444446680731008795285103109500816427649188289511087323074733383868605548071 : Int) * 1099511627776 < ((1604839851145 : Int)+1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6239105605333485730809189928614914060626276293387976606240167446730045885322625730483732002655373460685991809987741074022538439542530801275618614383504620853737190173179903 rfl
  have hBridge14 : (rdn q11EdgeS003G000082P02AtanPositive.lo) = N3.frac (1604839851145) 1099511627776 := root129_rdn_cert (1604839851145 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1604839851147 : Int)-1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) < (36789207350552894797996610673139115444981810733434377118569814471730834480300546250437086300243757095117616932457337970641408712773121200850973893530350952022194646312270297 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20755077006712262280442695225813838439359704553351847103586730216711687211758545179666504724155107927847425469246120255019630567898325816391278325582815246716909856564969471 rfl
  have hInt17 : (36789207350552894797996610673139115444981810733434377118569814471730834480300546250437086300243757095117616932457337970641408712773121200850973893530350952022194646312270297 : Int) * 1099511627776 ≤ (1604839851147 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4450030674088030118658865439758675032708439201179751775434613317628543020557448892934674986754354082214401998536092291751342307504991710119351336855379953283090143435030528 rfl
  have hBridge18 : (rup q11EdgeS003G000082P02AtanPositive.hi) = N3.frac (1604839851147) 1099511627776 := root129_rup_cert (1604839851147 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G000082P02AtanValue.lo = N3.frac (1604839851145) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G000082P02AtanValue.hi = N3.frac (1604839851147) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1604839851145 : Int) * 1099511627776 = (1604839851145 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G000082P02AtanPositive.lo) = q11EdgeS003G000082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1604839851147 : Int) * 1099511627776 = (1604839851147 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G000082P02AtanPositive.hi) = q11EdgeS003G000082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G000082P02 : EV := ⟨⟨((-204204036355 : Rat) / 549755813888), ((-204204036353 : Rat) / 549755813888)⟩, ⟨((703604014777 : Rat) / 1099511627776), ((351802007389 : Rat) / 549755813888)⟩, ⟨((1604839851145 : Rat) / 1099511627776), ((1604839851147 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G000082P02AtU_exact : edge q11EdgeS003G000082P02U q11EdgeS003G000082Y = q11EdgeS003G000082P02 := by
  refine q11Edge082_exact q11EdgeS003G000082P02U q11EdgeS003G000082Y q11EdgeS003G000082P02LogArgument q11EdgeS003G000082P02AtanArgument q11EdgeS003G000082P02LogValue q11EdgeS003G000082P02AtanValue q11EdgeS003G000082P02
    q11EdgeS003G000082P02LogArgument_exact q11EdgeS003G000082P02AtanArgument_exact q11EdgeS003G000082P02LogValue_exact q11EdgeS003G000082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P02U = N3.frac (9504071411412782009549) (5042953842797936005000) := rfl
  have hBridge5 : q11EdgeS003G000082Y = N3.frac (212251853710000000) (1008590768559587201) := rfl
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
  have hInt17 : 0 < (5042953842797936005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5042953842797936004999 rfl
  have hInt18 : (0 : Int) * 5042953842797936005000 ≤ (9504071411412782009549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9504071411412782009549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G000082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008590768559587201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008590768559587200 rfl
  have hInt22 : (0 : Int) * 1008590768559587201 ≤ (212251853710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212251853710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G000082P02LogValue.lo = N3.frac (703604014777) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G000082P02LogValue.hi = N3.frac (351802007389) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (703604014777 : Int) * (1099511627776 : Int) = (703604014777 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P02LogValue.lo) = N3.frac (703604014777) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (351802007389 : Int) * (549755813888 : Int) = (351802007389 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P02LogValue.hi) = N3.frac (351802007389) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G000082P02AtanValue.lo = N3.frac (1604839851145) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G000082P02AtanValue.hi = N3.frac (1604839851147) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((703604014777 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-395907612999 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P02LogValue.lo) - (1 : Rat)) = N3.frac (-395907612999) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5544786388493993031110628474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9504071411412782009549 : Int) * (-395907612999 : Int) * (5544786388493993031110628474880000 : Int) = (-3762734226264471411678475014527451 : Int) * 5042953842797936005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P02LogValue.lo) - (1 : Rat))) = N3.frac (-3762734226264471411678475014527451) (5544786388493993031110628474880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8663728732021864111110356992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (212251853710000000 : Int) * (1604839851145 : Int) * (8663728732021864111110356992 : Int) = (2661173697759427468733984375 : Int) * 1008590768559587201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G000082Y * q11EdgeS003G000082P02AtanValue.lo) = N3.frac (2661173697759427468733984375) (8663728732021864111110356992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5544786388493993031110628474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8663728732021864111110356992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5544786388493993031110628474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3762734226264471411678475014527451 : Int) * 8663728732021864111110356992 + (2661173697759427468733984375 : Int) * 5544786388493993031110628474880000) * (5544786388493993031110628474880000 : Int) = (-2059583059698437831688725014527451 : Int) * 5544786388493993031110628474880000 * 8663728732021864111110356992 := rfl
  have hBridge57 : ((q11EdgeS003G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P02AtanValue.lo)) = N3.frac (-2059583059698437831688725014527451) (5544786388493993031110628474880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((351802007389 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-197953806499 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P02LogValue.hi) - (1 : Rat)) = N3.frac (-197953806499) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2772393194246996515555314237440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9504071411412782009549 : Int) * (-197953806499 : Int) * (2772393194246996515555314237440000 : Int) = (-1881367113127483670133531116258951 : Int) * 5042953842797936005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1881367113127483670133531116258951) (2772393194246996515555314237440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8663728732021864111110356992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (212251853710000000 : Int) * (1604839851147 : Int) * (8663728732021864111110356992 : Int) = (2661173697762743903948203125 : Int) * 1008590768559587201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G000082Y * q11EdgeS003G000082P02AtanValue.hi) = N3.frac (2661173697762743903948203125) (8663728732021864111110356992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2772393194246996515555314237440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8663728732021864111110356992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2772393194246996515555314237440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1881367113127483670133531116258951 : Int) * 8663728732021864111110356992 + (2661173697762743903948203125 : Int) * 2772393194246996515555314237440000) * (2772393194246996515555314237440000 : Int) = (-1029791529843405620870106116258951 : Int) * 2772393194246996515555314237440000 * 8663728732021864111110356992 := rfl
  have hBridge77 : ((q11EdgeS003G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P02AtanValue.hi)) = N3.frac (-1029791529843405620870106116258951) (2772393194246996515555314237440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5544786388493993031110628474880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-408408072710 : Int) * 5544786388493993031110628474880000 ≤ (-2059583059698437831688725014527451 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4569049243652890553460552078721024 rfl
  have hInt80 : (-2059583059698437831688725014527451 : Int) * 1099511627776 < ((-408408072710 : Int)+1) * 5544786388493993031110628474880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 975737144841102477650076396158975 rfl
  have hBridge81 : (rdn ((q11EdgeS003G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P02AtanValue.lo))) = N3.frac (-408408072710) 1099511627776 := root129_rdn_cert (-408408072710 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2772393194246996515555314237440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-408408072706 : Int)-1) * 2772393194246996515555314237440000 < (-1029791529843405620870106116258951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359130458972140218895068009857023 rfl
  have hInt84 : (-1029791529843405620870106116258951 : Int) * 1099511627776 ≤ (-408408072706 : Int) * 2772393194246996515555314237440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2413262735274856296660246227582976 rfl
  have hBridge85 : (rup ((q11EdgeS003G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P02AtanValue.hi))) = N3.frac (-408408072706) 1099511627776 := root129_rup_cert (-408408072706 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G000082P02.g.lo = N3.frac (-204204036355) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-408408072710 : Int) * 549755813888 = (-204204036355 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P02AtanValue.lo))) = q11EdgeS003G000082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G000082P02.g.hi = N3.frac (-204204036353) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-408408072706 : Int) * 549755813888 = (-204204036353 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P02AtanValue.hi))) = q11EdgeS003G000082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G000082P02.l.lo = N3.frac (703604014777) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (703604014777 : Int) * 1099511627776 = (703604014777 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P02LogValue.lo) = q11EdgeS003G000082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G000082P02.l.hi = N3.frac (351802007389) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (351802007389 : Int) * 549755813888 = (351802007389 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P02LogValue.hi) = q11EdgeS003G000082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G000082P02.a.lo = N3.frac (1604839851145) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1604839851145 : Int) * 1099511627776 = (1604839851145 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G000082P02AtanValue.lo = q11EdgeS003G000082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G000082P02.a.hi = N3.frac (1604839851147) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1604839851147 : Int) * 1099511627776 = (1604839851147 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G000082P02AtanValue.hi = q11EdgeS003G000082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G000082P02_exact : edge (q11EdgeS003G000082X - pinnedEdge 2) q11EdgeS003G000082Y = q11EdgeS003G000082P02 := by
  rw [q11EdgeS003G000082P02U_exact]
  exact q11EdgeS003G000082P02AtU_exact

end Li2Lean.P0.Q11Data
end
