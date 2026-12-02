/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G001.Coordinates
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
def q11EdgeS003G001082F02U : Rat := ((24634624904000474434661 : Rat) / 5043673888841805445000)
def q11EdgeS003G001082F02LogArgument : Rat := ((608009895363176943926452883020176247558184921 : Rat) / 25438646296984620828154076727231648025000000)
def q11EdgeS003G001082F02AtanArgument : Rat := ((24634624904000474434661 : Rat) / 1070117377850000000000)
theorem q11EdgeS003G001082F02U_exact : q11EdgeS003G001082X + frequencyEdge 2 = q11EdgeS003G001082F02U := by
  have hBridge1 : q11EdgeS003G001082X = N3.frac (12025440181895960822161) (5043673888841805445000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025440181895960822161 : Int) * 2 + (5 : Int) * 5043673888841805445000) * (5043673888841805445000 : Int) = (24634624904000474434661 : Int) * 5043673888841805445000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G001082X + frequencyEdge 2) = N3.frac (24634624904000474434661) (5043673888841805445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G001082F02U = N3.frac (24634624904000474434661) (5043673888841805445000) := rfl
  have hInt9 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24634624904000474434661 : Int) * 5043673888841805445000 = (24634624904000474434661 : Int) * 5043673888841805445000 := rfl
  have hBridge12 : (q11EdgeS003G001082X + frequencyEdge 2) = q11EdgeS003G001082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G001082F02LogArgument_exact : q11EdgeS003G001082F02U ^ 2 + q11EdgeS003G001082Y ^ 2 = q11EdgeS003G001082F02LogArgument := by
  have hBridge1 : q11EdgeS003G001082F02U = N3.frac (24634624904000474434661) (5043673888841805445000) := rfl
  have hInt2 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24634624904000474434661 : Int) * (24634624904000474434661 : Int) * (25438646296984620828154076727231648025000000 : Int) = (606864744160800384255830383020176247558184921 : Int) * 5043673888841805445000 * 5043673888841805445000 := rfl
  have hBridge6 : (q11EdgeS003G001082F02U * q11EdgeS003G001082F02U) = N3.frac (606864744160800384255830383020176247558184921) (25438646296984620828154076727231648025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F02U ^ 2) = (q11EdgeS003G001082F02U * q11EdgeS003G001082F02U) := pow_two q11EdgeS003G001082F02U
  have hBridge8 : (q11EdgeS003G001082F02U ^ 2) = N3.frac (606864744160800384255830383020176247558184921) (25438646296984620828154076727231648025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
  have hInt10 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017545851879384833126163069089265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214023475570000000 : Int) * (214023475570000000 : Int) * (1017545851879384833126163069089265921 : Int) = (45806048095062386824900000000000000 : Int) * 1008734777768361089 * 1008734777768361089 := rfl
  have hBridge14 : (q11EdgeS003G001082Y * q11EdgeS003G001082Y) = N3.frac (45806048095062386824900000000000000) (1017545851879384833126163069089265921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G001082Y ^ 2) = (q11EdgeS003G001082Y * q11EdgeS003G001082Y) := pow_two q11EdgeS003G001082Y
  have hBridge16 : (q11EdgeS003G001082Y ^ 2) = N3.frac (45806048095062386824900000000000000) (1017545851879384833126163069089265921) := hBridge15.trans hBridge14
  have hInt17 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017545851879384833126163069089265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((606864744160800384255830383020176247558184921 : Int) * 1017545851879384833126163069089265921 + (45806048095062386824900000000000000 : Int) * 25438646296984620828154076727231648025000000) * (25438646296984620828154076727231648025000000 : Int) = (608009895363176943926452883020176247558184921 : Int) * 25438646296984620828154076727231648025000000 * 1017545851879384833126163069089265921 := rfl
  have hBridge21 : ((q11EdgeS003G001082F02U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = N3.frac (608009895363176943926452883020176247558184921) (25438646296984620828154076727231648025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G001082F02LogArgument = N3.frac (608009895363176943926452883020176247558184921) (25438646296984620828154076727231648025000000) := rfl
  have hInt23 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (608009895363176943926452883020176247558184921 : Int) * 25438646296984620828154076727231648025000000 = (608009895363176943926452883020176247558184921 : Int) * 25438646296984620828154076727231648025000000 := rfl
  have hBridge26 : ((q11EdgeS003G001082F02U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = q11EdgeS003G001082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G001082F02AtanArgument_exact : q11EdgeS003G001082F02U / q11EdgeS003G001082Y = q11EdgeS003G001082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G001082F02U = N3.frac (24634624904000474434661) (5043673888841805445000) := rfl
  have hBridge2 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214023475570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24634624904000474434661 : Int) * 1008734777768361089 * (1070117377850000000000 : Int) = (24634624904000474434661 : Int) * 5043673888841805445000 * (214023475570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G001082F02U / q11EdgeS003G001082Y) = N3.frac (24634624904000474434661) (1070117377850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G001082F02AtanArgument = N3.frac (24634624904000474434661) (1070117377850000000000) := rfl
  have hInt10 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24634624904000474434661 : Int) * 1070117377850000000000 = (24634624904000474434661 : Int) * 1070117377850000000000 := rfl
  have hBridge13 : (q11EdgeS003G001082F02U / q11EdgeS003G001082Y) = q11EdgeS003G001082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G001082F02LogK : Int := 5
def q11EdgeS003G001082F02LogDown : Rat := ((12831768767 : Rat) / 17179869184)
def q11EdgeS003G001082F02LogUp : Rat := ((821233201089 : Rat) / 1099511627776)
def q11EdgeS003G001082F02LogY : Rat := ((-4348100417 : Rat) / 30011637951)
theorem q11EdgeS003G001082F02LogK_exact : logRed q11EdgeS003G001082F02LogArgument = q11EdgeS003G001082F02LogK := by
  have hBridge1 : q11EdgeS003G001082F02LogArgument = N3.frac (608009895363176943926452883020176247558184921) (25438646296984620828154076727231648025000000) := rfl
  have hInt2 : (25438646296984620828154076727231648025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3839597588335096962188877464046949117506519 : Int) * 608009895363176943926452883020176247558184921 + (91770344249687973038008590648495175315704841 : Int) * 25438646296984620828154076727231648025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G001082F02LogArgument.num = (608009895363176943926452883020176247558184921 : Int) ∧ q11EdgeS003G001082F02LogArgument.den = (25438646296984620828154076727231648025000000 : Nat) := N3.canonical hInt2 (-3839597588335096962188877464046949117506519) (91770344249687973038008590648495175315704841) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 608009895363176943926452883020176247558184921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (608009895363176943926452883020176247558184921 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 608009895363176943926452883020176247558184921 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25438646296984620828154076727231648025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25438646296984620828154076727231648025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25438646296984620828154076727231648025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (407018340751753933250465227635706368400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (608009895363176943926452883020176247558184921 : Int) * 1 * (407018340751753933250465227635706368400000000 : Int) = (608009895363176943926452883020176247558184921 : Int) * 25438646296984620828154076727231648025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G001082F02LogArgument / pow2z (4 : Int)) = N3.frac (608009895363176943926452883020176247558184921) (407018340751753933250465227635706368400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (407018340751753933250465227635706368400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407018340751753933250465227635706368399999999 rfl
  have hInt41 : (4 : Int) * 407018340751753933250465227635706368400000000 < (608009895363176943926452883020176247558184921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195956323082515098777497738517703269074554762 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G001082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G001082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G001082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 608009895363176943926452883020176247558184921 : Int) - (Nat.log2 25438646296984620828154076727231648025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G001082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G001082F02LogDown_exact : rdn (q11EdgeS003G001082F02LogArgument / pow2z q11EdgeS003G001082F02LogK) = q11EdgeS003G001082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G001082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G001082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G001082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F02LogArgument = N3.frac (608009895363176943926452883020176247558184921) (25438646296984620828154076727231648025000000) := rfl
  have hInt10 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (814036681503507866500930455271412736800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (608009895363176943926452883020176247558184921 : Int) * 1 * (814036681503507866500930455271412736800000000 : Int) = (608009895363176943926452883020176247558184921 : Int) * 25438646296984620828154076727231648025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F02LogArgument / pow2z q11EdgeS003G001082F02LogK) = N3.frac (608009895363176943926452883020176247558184921) (814036681503507866500930455271412736800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (814036681503507866500930455271412736800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (821233201088 : Int) * 814036681503507866500930455271412736800000000 ≤ (608009895363176943926452883020176247558184921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 503630399738806722270611304792630122327965696 rfl
  have hInt18 : (608009895363176943926452883020176247558184921 : Int) * 1099511627776 < ((821233201088 : Int)+1) * 814036681503507866500930455271412736800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310406281764701144230319150478782614472034303 rfl
  have hBridge19 : (rdn (q11EdgeS003G001082F02LogArgument / pow2z q11EdgeS003G001082F02LogK)) = N3.frac (821233201088) 1099511627776 := root129_rdn_cert (821233201088 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G001082F02LogDown = N3.frac (12831768767) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (821233201088 : Int) * 17179869184 = (12831768767 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G001082F02LogArgument / pow2z q11EdgeS003G001082F02LogK)) = q11EdgeS003G001082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G001082F02LogUp_exact : rup (q11EdgeS003G001082F02LogArgument / pow2z q11EdgeS003G001082F02LogK) = q11EdgeS003G001082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G001082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G001082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G001082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F02LogArgument = N3.frac (608009895363176943926452883020176247558184921) (25438646296984620828154076727231648025000000) := rfl
  have hInt10 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (814036681503507866500930455271412736800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (608009895363176943926452883020176247558184921 : Int) * 1 * (814036681503507866500930455271412736800000000 : Int) = (608009895363176943926452883020176247558184921 : Int) * 25438646296984620828154076727231648025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F02LogArgument / pow2z q11EdgeS003G001082F02LogK) = N3.frac (608009895363176943926452883020176247558184921) (814036681503507866500930455271412736800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (814036681503507866500930455271412736800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((821233201089 : Int)-1) * 814036681503507866500930455271412736800000000 < (608009895363176943926452883020176247558184921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 503630399738806722270611304792630122327965695 rfl
  have hInt18 : (608009895363176943926452883020176247558184921 : Int) * 1099511627776 ≤ (821233201089 : Int) * 814036681503507866500930455271412736800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 310406281764701144230319150478782614472034304 rfl
  have hBridge19 : (rup (q11EdgeS003G001082F02LogArgument / pow2z q11EdgeS003G001082F02LogK)) = N3.frac (821233201089) 1099511627776 := root129_rup_cert (821233201089 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G001082F02LogUp = N3.frac (821233201089) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (821233201089 : Int) * 1099511627776 = (821233201089 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G001082F02LogArgument / pow2z q11EdgeS003G001082F02LogK)) = q11EdgeS003G001082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G001082F02LogY_exact : logCoordinate q11EdgeS003G001082F02LogDown = q11EdgeS003G001082F02LogY := by
  have hBridge1 : q11EdgeS003G001082F02LogDown = N3.frac (12831768767) (17179869184) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12831768767 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-4348100417 : Int) * 17179869184 * 1 := rfl
  have hBridge7 : (q11EdgeS003G001082F02LogDown - (1 : Rat)) = N3.frac (-4348100417) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((12831768767 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (30011637951 : Int) * 17179869184 * 1 := rfl
  have hBridge13 : (q11EdgeS003G001082F02LogDown + (1 : Rat)) = N3.frac (30011637951) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-4348100417 : Int) * 17179869184 * (30011637951 : Int) = (-4348100417 : Int) * 17179869184 * (30011637951 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G001082F02LogDown - (1 : Rat)) / (q11EdgeS003G001082F02LogDown + (1 : Rat))) = N3.frac (-4348100417) (30011637951) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G001082F02LogDown = ((q11EdgeS003G001082F02LogDown - (1 : Rat)) / (q11EdgeS003G001082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G001082F02LogDown = N3.frac (-4348100417) (30011637951) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G001082F02LogY = N3.frac (-4348100417) (30011637951) := rfl
  have hInt23 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-4348100417 : Int) * 30011637951 = (-4348100417 : Int) * 30011637951 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G001082F02LogDown = q11EdgeS003G001082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G001082F02LogH0 : Rat := ((229839347920871140194553693621709444030604641067476690850809616737884906206088367140037286168141685418981132 : Rat) / 228222109842408230227413588939460987373832858393938129879597568058209100353805961400808257313511290851920385)
def q11EdgeS003G001082F02LogH1 : Rat := ((85541099423119787243449271361176454366599338701269881619636407664112537723879249251723 : Rat) / 253383492936850180383146127243927739037951556603053993472337030294252585712921270336385)
def q11EdgeS003G001082F02LogH2 : Rat := ((57121358887600840493862814505765389868441313257566569722654176352 : Rat) / 281318906994648106943220449774874873312184922907507220838434352385)
def q11EdgeS003G001082F02LogH3 : Rat := ((9072024978681769890612871673104305471275575 : Rat) / 62466837531825578867247624704236776660793677)
def q11EdgeS003G001082F02LogH4 : Rat := ((1119759592516419825268 : Rat) / 9907682537520938262411)
def q11EdgeS003G001082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082F02LogP1 : Rat := ((18905977236315573889 : Rat) / 900698412501903478401)
def q11EdgeS003G001082F02LogP2 : Rat := ((357435975260082665219519568487418584321 : Rat) / 811257630283449076198021100055023073516801)
def q11EdgeS003G001082F02LogP3 : Rat := ((6757676411707379508899777977804487536515349046981052394369 : Rat) / 730698459726358719333040129285389281330350449110408365814115201)
def q11EdgeS003G001082F02LogP4 : Rat := ((127760476410126427114318124735448167671697225660368249298211862997487787031041 : Rat) / 658138942693117351644535395438773348150523523644296086941135143621435287566029273601)
def q11EdgeS003G001082F02LogP5 : Rat := ((2415436658710683101306547991496731998464971344249358757341319458938813065148929589566065372088449 : Rat) / 592784700889372026564710620621976590581384047776462675011941735216127533386508990651450018996133222992001)
def q11EdgeS003G001082F02LogP6 : Rat := ((45666190485346324563333974177104625062213297825317029211270561501711444008613744822115913117558623644445147902908161 : Rat) / 533920239046473075323328849659123602643984301511183370816387788229729327228823756623400999181409383617893980190896290499270401)
theorem q11EdgeS003G001082F02LogH6_exact : hsum (q11EdgeS003G001082F02LogY ^ 2) 6 0 = q11EdgeS003G001082F02LogH6 := by
  have hBridge1 : q11EdgeS003G001082F02LogY = N3.frac (-4348100417) (30011637951) := rfl
  have hInt2 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4348100417 : Int) * (-4348100417 : Int) * (900698412501903478401 : Int) = (18905977236315573889 : Int) * 30011637951 * 30011637951 := rfl
  have hBridge6 : (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogY) = N3.frac (18905977236315573889) (900698412501903478401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F02LogY ^ 2) = (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogY) := pow_two q11EdgeS003G001082F02LogY
  have hBridge8 : (q11EdgeS003G001082F02LogY ^ 2) = N3.frac (18905977236315573889) (900698412501903478401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G001082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G001082F02LogH5_exact : hsum (q11EdgeS003G001082F02LogY ^ 2) 5 1 = q11EdgeS003G001082F02LogH5 := by
  have hBridge1 : q11EdgeS003G001082F02LogY = N3.frac (-4348100417) (30011637951) := rfl
  have hInt2 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4348100417 : Int) * (-4348100417 : Int) * (900698412501903478401 : Int) = (18905977236315573889 : Int) * 30011637951 * 30011637951 := rfl
  have hBridge6 : (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogY) = N3.frac (18905977236315573889) (900698412501903478401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F02LogY ^ 2) = (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogY) := pow_two q11EdgeS003G001082F02LogY
  have hBridge8 : (q11EdgeS003G001082F02LogY ^ 2) = N3.frac (18905977236315573889) (900698412501903478401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18905977236315573889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 900698412501903478401 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G001082F02LogY ^ 2) * q11EdgeS003G001082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082F02LogY ^ 2) * q11EdgeS003G001082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082F02LogY ^ 2) * q11EdgeS003G001082F02LogH6)) = q11EdgeS003G001082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082F02LogY ^ 2) 5 0 q11EdgeS003G001082F02LogH6 q11EdgeS003G001082F02LogH5 q11EdgeS003G001082F02LogH6_exact hBridge32
theorem q11EdgeS003G001082F02LogH4_exact : hsum (q11EdgeS003G001082F02LogY ^ 2) 4 2 = q11EdgeS003G001082F02LogH4 := by
  have hBridge1 : q11EdgeS003G001082F02LogY = N3.frac (-4348100417) (30011637951) := rfl
  have hInt2 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4348100417 : Int) * (-4348100417 : Int) * (900698412501903478401 : Int) = (18905977236315573889 : Int) * 30011637951 * 30011637951 := rfl
  have hBridge6 : (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogY) = N3.frac (18905977236315573889) (900698412501903478401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F02LogY ^ 2) = (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogY) := pow_two q11EdgeS003G001082F02LogY
  have hBridge8 : (q11EdgeS003G001082F02LogY ^ 2) = N3.frac (18905977236315573889) (900698412501903478401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F02LogH4 = N3.frac (1119759592516419825268) (9907682537520938262411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9907682537520938262411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18905977236315573889 : Int) * (1 : Int) * (9907682537520938262411 : Int) = (18905977236315573889 : Int) * 900698412501903478401 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G001082F02LogY ^ 2) * q11EdgeS003G001082F02LogH5) = N3.frac (18905977236315573889) (9907682537520938262411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9907682537520938262411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9907682537520938262411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9907682537520938262411 + (18905977236315573889 : Int) * 9) * (9907682537520938262411 : Int) = (1119759592516419825268 : Int) * 9 * 9907682537520938262411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082F02LogY ^ 2) * q11EdgeS003G001082F02LogH5)) = N3.frac (1119759592516419825268) (9907682537520938262411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9907682537520938262411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9907682537520938262411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1119759592516419825268 : Int) * 9907682537520938262411 = (1119759592516419825268 : Int) * 9907682537520938262411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082F02LogY ^ 2) * q11EdgeS003G001082F02LogH5)) = q11EdgeS003G001082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082F02LogY ^ 2) 4 1 q11EdgeS003G001082F02LogH5 q11EdgeS003G001082F02LogH4 q11EdgeS003G001082F02LogH5_exact hBridge32
theorem q11EdgeS003G001082F02LogH3_exact : hsum (q11EdgeS003G001082F02LogY ^ 2) 3 3 = q11EdgeS003G001082F02LogH3 := by
  have hBridge1 : q11EdgeS003G001082F02LogY = N3.frac (-4348100417) (30011637951) := rfl
  have hInt2 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4348100417 : Int) * (-4348100417 : Int) * (900698412501903478401 : Int) = (18905977236315573889 : Int) * 30011637951 * 30011637951 := rfl
  have hBridge6 : (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogY) = N3.frac (18905977236315573889) (900698412501903478401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F02LogY ^ 2) = (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogY) := pow_two q11EdgeS003G001082F02LogY
  have hBridge8 : (q11EdgeS003G001082F02LogY ^ 2) = N3.frac (18905977236315573889) (900698412501903478401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F02LogH3 = N3.frac (9072024978681769890612871673104305471275575) (62466837531825578867247624704236776660793677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082F02LogH4 = N3.frac (1119759592516419825268) (9907682537520938262411) := rfl
  have hInt19 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9907682537520938262411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8923833933117939838178232100605253808684811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18905977236315573889 : Int) * (1119759592516419825268 : Int) * (8923833933117939838178232100605253808684811 : Int) = (21170149366261436062091367499864523227252 : Int) * 900698412501903478401 * 9907682537520938262411 := rfl
  have hBridge23 : ((q11EdgeS003G001082F02LogY ^ 2) * q11EdgeS003G001082F02LogH4) = N3.frac (21170149366261436062091367499864523227252) (8923833933117939838178232100605253808684811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8923833933117939838178232100605253808684811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (62466837531825578867247624704236776660793677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8923833933117939838178232100605253808684811 + (21170149366261436062091367499864523227252 : Int) * 7) * (62466837531825578867247624704236776660793677 : Int) = (9072024978681769890612871673104305471275575 : Int) * 7 * 8923833933117939838178232100605253808684811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082F02LogY ^ 2) * q11EdgeS003G001082F02LogH4)) = N3.frac (9072024978681769890612871673104305471275575) (62466837531825578867247624704236776660793677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62466837531825578867247624704236776660793677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (62466837531825578867247624704236776660793677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9072024978681769890612871673104305471275575 : Int) * 62466837531825578867247624704236776660793677 = (9072024978681769890612871673104305471275575 : Int) * 62466837531825578867247624704236776660793677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082F02LogY ^ 2) * q11EdgeS003G001082F02LogH4)) = q11EdgeS003G001082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082F02LogY ^ 2) 3 2 q11EdgeS003G001082F02LogH4 q11EdgeS003G001082F02LogH3 q11EdgeS003G001082F02LogH4_exact hBridge32
theorem q11EdgeS003G001082F02LogH2_exact : hsum (q11EdgeS003G001082F02LogY ^ 2) 2 4 = q11EdgeS003G001082F02LogH2 := by
  have hBridge1 : q11EdgeS003G001082F02LogY = N3.frac (-4348100417) (30011637951) := rfl
  have hInt2 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4348100417 : Int) * (-4348100417 : Int) * (900698412501903478401 : Int) = (18905977236315573889 : Int) * 30011637951 * 30011637951 := rfl
  have hBridge6 : (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogY) = N3.frac (18905977236315573889) (900698412501903478401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F02LogY ^ 2) = (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogY) := pow_two q11EdgeS003G001082F02LogY
  have hBridge8 : (q11EdgeS003G001082F02LogY ^ 2) = N3.frac (18905977236315573889) (900698412501903478401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F02LogH2 = N3.frac (57121358887600840493862814505765389868441313257566569722654176352) (281318906994648106943220449774874873312184922907507220838434352385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082F02LogH3 = N3.frac (9072024978681769890612871673104305471275575) (62466837531825578867247624704236776660793677) := rfl
  have hInt19 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (62466837531825578867247624704236776660793677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56263781398929621388644089954974974662436984581501444167686870477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18905977236315573889 : Int) * (9072024978681769890612871673104305471275575 : Int) * (56263781398929621388644089954974974662436984581501444167686870477 : Int) = (171515497734243821043744910158083041200865735213025110993461175 : Int) * 900698412501903478401 * 62466837531825578867247624704236776660793677 := rfl
  have hBridge23 : ((q11EdgeS003G001082F02LogY ^ 2) * q11EdgeS003G001082F02LogH3) = N3.frac (171515497734243821043744910158083041200865735213025110993461175) (56263781398929621388644089954974974662436984581501444167686870477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56263781398929621388644089954974974662436984581501444167686870477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (281318906994648106943220449774874873312184922907507220838434352385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56263781398929621388644089954974974662436984581501444167686870477 + (171515497734243821043744910158083041200865735213025110993461175 : Int) * 5) * (281318906994648106943220449774874873312184922907507220838434352385 : Int) = (57121358887600840493862814505765389868441313257566569722654176352 : Int) * 5 * 56263781398929621388644089954974974662436984581501444167686870477 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082F02LogY ^ 2) * q11EdgeS003G001082F02LogH3)) = N3.frac (57121358887600840493862814505765389868441313257566569722654176352) (281318906994648106943220449774874873312184922907507220838434352385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (281318906994648106943220449774874873312184922907507220838434352385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (281318906994648106943220449774874873312184922907507220838434352385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57121358887600840493862814505765389868441313257566569722654176352 : Int) * 281318906994648106943220449774874873312184922907507220838434352385 = (57121358887600840493862814505765389868441313257566569722654176352 : Int) * 281318906994648106943220449774874873312184922907507220838434352385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082F02LogY ^ 2) * q11EdgeS003G001082F02LogH3)) = q11EdgeS003G001082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082F02LogY ^ 2) 2 3 q11EdgeS003G001082F02LogH3 q11EdgeS003G001082F02LogH2 q11EdgeS003G001082F02LogH3_exact hBridge32
theorem q11EdgeS003G001082F02LogH1_exact : hsum (q11EdgeS003G001082F02LogY ^ 2) 1 5 = q11EdgeS003G001082F02LogH1 := by
  have hBridge1 : q11EdgeS003G001082F02LogY = N3.frac (-4348100417) (30011637951) := rfl
  have hInt2 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4348100417 : Int) * (-4348100417 : Int) * (900698412501903478401 : Int) = (18905977236315573889 : Int) * 30011637951 * 30011637951 := rfl
  have hBridge6 : (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogY) = N3.frac (18905977236315573889) (900698412501903478401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F02LogY ^ 2) = (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogY) := pow_two q11EdgeS003G001082F02LogY
  have hBridge8 : (q11EdgeS003G001082F02LogY ^ 2) = N3.frac (18905977236315573889) (900698412501903478401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F02LogH1 = N3.frac (85541099423119787243449271361176454366599338701269881619636407664112537723879249251723) (253383492936850180383146127243927739037951556603053993472337030294252585712921270336385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082F02LogH2 = N3.frac (57121358887600840493862814505765389868441313257566569722654176352) (281318906994648106943220449774874873312184922907507220838434352385) := rfl
  have hInt19 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (281318906994648106943220449774874873312184922907507220838434352385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (253383492936850180383146127243927739037951556603053993472337030294252585712921270336385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18905977236315573889 : Int) * (57121358887600840493862814505765389868441313257566569722654176352 : Int) * (253383492936850180383146127243927739037951556603053993472337030294252585712921270336385 : Int) = (1079935110836393782400562279867208020615486500251883795524064232695009152905492472928 : Int) * 900698412501903478401 * 281318906994648106943220449774874873312184922907507220838434352385 := rfl
  have hBridge23 : ((q11EdgeS003G001082F02LogY ^ 2) * q11EdgeS003G001082F02LogH2) = N3.frac (1079935110836393782400562279867208020615486500251883795524064232695009152905492472928) (253383492936850180383146127243927739037951556603053993472337030294252585712921270336385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (253383492936850180383146127243927739037951556603053993472337030294252585712921270336385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (253383492936850180383146127243927739037951556603053993472337030294252585712921270336385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 253383492936850180383146127243927739037951556603053993472337030294252585712921270336385 + (1079935110836393782400562279867208020615486500251883795524064232695009152905492472928 : Int) * 3) * (253383492936850180383146127243927739037951556603053993472337030294252585712921270336385 : Int) = (85541099423119787243449271361176454366599338701269881619636407664112537723879249251723 : Int) * 3 * 253383492936850180383146127243927739037951556603053993472337030294252585712921270336385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082F02LogY ^ 2) * q11EdgeS003G001082F02LogH2)) = N3.frac (85541099423119787243449271361176454366599338701269881619636407664112537723879249251723) (253383492936850180383146127243927739037951556603053993472337030294252585712921270336385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (253383492936850180383146127243927739037951556603053993472337030294252585712921270336385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (253383492936850180383146127243927739037951556603053993472337030294252585712921270336385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85541099423119787243449271361176454366599338701269881619636407664112537723879249251723 : Int) * 253383492936850180383146127243927739037951556603053993472337030294252585712921270336385 = (85541099423119787243449271361176454366599338701269881619636407664112537723879249251723 : Int) * 253383492936850180383146127243927739037951556603053993472337030294252585712921270336385 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082F02LogY ^ 2) * q11EdgeS003G001082F02LogH2)) = q11EdgeS003G001082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082F02LogY ^ 2) 1 4 q11EdgeS003G001082F02LogH2 q11EdgeS003G001082F02LogH1 q11EdgeS003G001082F02LogH2_exact hBridge32
theorem q11EdgeS003G001082F02LogH0_exact : hsum (q11EdgeS003G001082F02LogY ^ 2) 0 6 = q11EdgeS003G001082F02LogH0 := by
  have hBridge1 : q11EdgeS003G001082F02LogY = N3.frac (-4348100417) (30011637951) := rfl
  have hInt2 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4348100417 : Int) * (-4348100417 : Int) * (900698412501903478401 : Int) = (18905977236315573889 : Int) * 30011637951 * 30011637951 := rfl
  have hBridge6 : (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogY) = N3.frac (18905977236315573889) (900698412501903478401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F02LogY ^ 2) = (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogY) := pow_two q11EdgeS003G001082F02LogY
  have hBridge8 : (q11EdgeS003G001082F02LogY ^ 2) = N3.frac (18905977236315573889) (900698412501903478401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F02LogH0 = N3.frac (229839347920871140194553693621709444030604641067476690850809616737884906206088367140037286168141685418981132) (228222109842408230227413588939460987373832858393938129879597568058209100353805961400808257313511290851920385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082F02LogH1 = N3.frac (85541099423119787243449271361176454366599338701269881619636407664112537723879249251723) (253383492936850180383146127243927739037951556603053993472337030294252585712921270336385) := rfl
  have hInt19 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (253383492936850180383146127243927739037951556603053993472337030294252585712921270336385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (228222109842408230227413588939460987373832858393938129879597568058209100353805961400808257313511290851920385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18905977236315573889 : Int) * (85541099423119787243449271361176454366599338701269881619636407664112537723879249251723 : Int) * (228222109842408230227413588939460987373832858393938129879597568058209100353805961400808257313511290851920385 : Int) = (1617238078462909967140104682248456656771782673538560971212048679675805852282405739229028854630394567060747 : Int) * 900698412501903478401 * 253383492936850180383146127243927739037951556603053993472337030294252585712921270336385 := rfl
  have hBridge23 : ((q11EdgeS003G001082F02LogY ^ 2) * q11EdgeS003G001082F02LogH1) = N3.frac (1617238078462909967140104682248456656771782673538560971212048679675805852282405739229028854630394567060747) (228222109842408230227413588939460987373832858393938129879597568058209100353805961400808257313511290851920385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (228222109842408230227413588939460987373832858393938129879597568058209100353805961400808257313511290851920385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (228222109842408230227413588939460987373832858393938129879597568058209100353805961400808257313511290851920385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 228222109842408230227413588939460987373832858393938129879597568058209100353805961400808257313511290851920385 + (1617238078462909967140104682248456656771782673538560971212048679675805852282405739229028854630394567060747 : Int) * 1) * (228222109842408230227413588939460987373832858393938129879597568058209100353805961400808257313511290851920385 : Int) = (229839347920871140194553693621709444030604641067476690850809616737884906206088367140037286168141685418981132 : Int) * 1 * 228222109842408230227413588939460987373832858393938129879597568058209100353805961400808257313511290851920385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082F02LogY ^ 2) * q11EdgeS003G001082F02LogH1)) = N3.frac (229839347920871140194553693621709444030604641067476690850809616737884906206088367140037286168141685418981132) (228222109842408230227413588939460987373832858393938129879597568058209100353805961400808257313511290851920385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (228222109842408230227413588939460987373832858393938129879597568058209100353805961400808257313511290851920385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (228222109842408230227413588939460987373832858393938129879597568058209100353805961400808257313511290851920385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (229839347920871140194553693621709444030604641067476690850809616737884906206088367140037286168141685418981132 : Int) * 228222109842408230227413588939460987373832858393938129879597568058209100353805961400808257313511290851920385 = (229839347920871140194553693621709444030604641067476690850809616737884906206088367140037286168141685418981132 : Int) * 228222109842408230227413588939460987373832858393938129879597568058209100353805961400808257313511290851920385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082F02LogY ^ 2) * q11EdgeS003G001082F02LogH1)) = q11EdgeS003G001082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082F02LogY ^ 2) 0 5 q11EdgeS003G001082F02LogH1 q11EdgeS003G001082F02LogH0 q11EdgeS003G001082F02LogH1_exact hBridge32
theorem q11EdgeS003G001082F02LogP0_exact : (q11EdgeS003G001082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G001082F02LogP0 := by
  have hBridge1 : q11EdgeS003G001082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G001082F02LogP1_exact : (q11EdgeS003G001082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G001082F02LogP1 := by
  have hBridge1 : q11EdgeS003G001082F02LogP1 = N3.frac (18905977236315573889) (900698412501903478401) := rfl
  have hBridge2 : q11EdgeS003G001082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082F02LogY = N3.frac (-4348100417) (30011637951) := rfl
  have hInt4 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4348100417 : Int) * (-4348100417 : Int) * (900698412501903478401 : Int) = (18905977236315573889 : Int) * 30011637951 * 30011637951 := rfl
  have hBridge8 : (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogY) = N3.frac (18905977236315573889) (900698412501903478401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F02LogY ^ 2) = (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogY) := pow_two q11EdgeS003G001082F02LogY
  have hBridge10 : (q11EdgeS003G001082F02LogY ^ 2) = N3.frac (18905977236315573889) (900698412501903478401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18905977236315573889 : Int) * (900698412501903478401 : Int) = (18905977236315573889 : Int) * 1 * 900698412501903478401 := rfl
  have hBridge15 : (q11EdgeS003G001082F02LogP0 * (q11EdgeS003G001082F02LogY ^ 2)) = N3.frac (18905977236315573889) (900698412501903478401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18905977236315573889 : Int) * 900698412501903478401 = (18905977236315573889 : Int) * 900698412501903478401 := rfl
  have hBridge19 : (q11EdgeS003G001082F02LogP0 * (q11EdgeS003G001082F02LogY ^ 2)) = q11EdgeS003G001082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F02LogY ^ 2) 0 q11EdgeS003G001082F02LogP0 q11EdgeS003G001082F02LogP1 q11EdgeS003G001082F02LogP0_exact hBridge19
theorem q11EdgeS003G001082F02LogP2_exact : (q11EdgeS003G001082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G001082F02LogP2 := by
  have hBridge1 : q11EdgeS003G001082F02LogP2 = N3.frac (357435975260082665219519568487418584321) (811257630283449076198021100055023073516801) := rfl
  have hBridge2 : q11EdgeS003G001082F02LogP1 = N3.frac (18905977236315573889) (900698412501903478401) := rfl
  have hBridge3 : q11EdgeS003G001082F02LogY = N3.frac (-4348100417) (30011637951) := rfl
  have hInt4 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4348100417 : Int) * (-4348100417 : Int) * (900698412501903478401 : Int) = (18905977236315573889 : Int) * 30011637951 * 30011637951 := rfl
  have hBridge8 : (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogY) = N3.frac (18905977236315573889) (900698412501903478401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F02LogY ^ 2) = (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogY) := pow_two q11EdgeS003G001082F02LogY
  have hBridge10 : (q11EdgeS003G001082F02LogY ^ 2) = N3.frac (18905977236315573889) (900698412501903478401) := hBridge9.trans hBridge8
  have hInt11 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (811257630283449076198021100055023073516801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18905977236315573889 : Int) * (18905977236315573889 : Int) * (811257630283449076198021100055023073516801 : Int) = (357435975260082665219519568487418584321 : Int) * 900698412501903478401 * 900698412501903478401 := rfl
  have hBridge15 : (q11EdgeS003G001082F02LogP1 * (q11EdgeS003G001082F02LogY ^ 2)) = N3.frac (357435975260082665219519568487418584321) (811257630283449076198021100055023073516801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (811257630283449076198021100055023073516801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (811257630283449076198021100055023073516801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (357435975260082665219519568487418584321 : Int) * 811257630283449076198021100055023073516801 = (357435975260082665219519568487418584321 : Int) * 811257630283449076198021100055023073516801 := rfl
  have hBridge19 : (q11EdgeS003G001082F02LogP1 * (q11EdgeS003G001082F02LogY ^ 2)) = q11EdgeS003G001082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F02LogY ^ 2) 1 q11EdgeS003G001082F02LogP1 q11EdgeS003G001082F02LogP2 q11EdgeS003G001082F02LogP1_exact hBridge19
theorem q11EdgeS003G001082F02LogP3_exact : (q11EdgeS003G001082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G001082F02LogP3 := by
  have hBridge1 : q11EdgeS003G001082F02LogP3 = N3.frac (6757676411707379508899777977804487536515349046981052394369) (730698459726358719333040129285389281330350449110408365814115201) := rfl
  have hBridge2 : q11EdgeS003G001082F02LogP2 = N3.frac (357435975260082665219519568487418584321) (811257630283449076198021100055023073516801) := rfl
  have hBridge3 : q11EdgeS003G001082F02LogY = N3.frac (-4348100417) (30011637951) := rfl
  have hInt4 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4348100417 : Int) * (-4348100417 : Int) * (900698412501903478401 : Int) = (18905977236315573889 : Int) * 30011637951 * 30011637951 := rfl
  have hBridge8 : (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogY) = N3.frac (18905977236315573889) (900698412501903478401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F02LogY ^ 2) = (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogY) := pow_two q11EdgeS003G001082F02LogY
  have hBridge10 : (q11EdgeS003G001082F02LogY ^ 2) = N3.frac (18905977236315573889) (900698412501903478401) := hBridge9.trans hBridge8
  have hInt11 : (811257630283449076198021100055023073516801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (730698459726358719333040129285389281330350449110408365814115201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (357435975260082665219519568487418584321 : Int) * (18905977236315573889 : Int) * (730698459726358719333040129285389281330350449110408365814115201 : Int) = (6757676411707379508899777977804487536515349046981052394369 : Int) * 811257630283449076198021100055023073516801 * 900698412501903478401 := rfl
  have hBridge15 : (q11EdgeS003G001082F02LogP2 * (q11EdgeS003G001082F02LogY ^ 2)) = N3.frac (6757676411707379508899777977804487536515349046981052394369) (730698459726358719333040129285389281330350449110408365814115201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (730698459726358719333040129285389281330350449110408365814115201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (730698459726358719333040129285389281330350449110408365814115201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6757676411707379508899777977804487536515349046981052394369 : Int) * 730698459726358719333040129285389281330350449110408365814115201 = (6757676411707379508899777977804487536515349046981052394369 : Int) * 730698459726358719333040129285389281330350449110408365814115201 := rfl
  have hBridge19 : (q11EdgeS003G001082F02LogP2 * (q11EdgeS003G001082F02LogY ^ 2)) = q11EdgeS003G001082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F02LogY ^ 2) 2 q11EdgeS003G001082F02LogP2 q11EdgeS003G001082F02LogP3 q11EdgeS003G001082F02LogP2_exact hBridge19
theorem q11EdgeS003G001082F02LogP4_exact : (q11EdgeS003G001082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G001082F02LogP4 := by
  have hBridge1 : q11EdgeS003G001082F02LogP4 = N3.frac (127760476410126427114318124735448167671697225660368249298211862997487787031041) (658138942693117351644535395438773348150523523644296086941135143621435287566029273601) := rfl
  have hBridge2 : q11EdgeS003G001082F02LogP3 = N3.frac (6757676411707379508899777977804487536515349046981052394369) (730698459726358719333040129285389281330350449110408365814115201) := rfl
  have hBridge3 : q11EdgeS003G001082F02LogY = N3.frac (-4348100417) (30011637951) := rfl
  have hInt4 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4348100417 : Int) * (-4348100417 : Int) * (900698412501903478401 : Int) = (18905977236315573889 : Int) * 30011637951 * 30011637951 := rfl
  have hBridge8 : (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogY) = N3.frac (18905977236315573889) (900698412501903478401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F02LogY ^ 2) = (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogY) := pow_two q11EdgeS003G001082F02LogY
  have hBridge10 : (q11EdgeS003G001082F02LogY ^ 2) = N3.frac (18905977236315573889) (900698412501903478401) := hBridge9.trans hBridge8
  have hInt11 : (730698459726358719333040129285389281330350449110408365814115201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (658138942693117351644535395438773348150523523644296086941135143621435287566029273601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6757676411707379508899777977804487536515349046981052394369 : Int) * (18905977236315573889 : Int) * (658138942693117351644535395438773348150523523644296086941135143621435287566029273601 : Int) = (127760476410126427114318124735448167671697225660368249298211862997487787031041 : Int) * 730698459726358719333040129285389281330350449110408365814115201 * 900698412501903478401 := rfl
  have hBridge15 : (q11EdgeS003G001082F02LogP3 * (q11EdgeS003G001082F02LogY ^ 2)) = N3.frac (127760476410126427114318124735448167671697225660368249298211862997487787031041) (658138942693117351644535395438773348150523523644296086941135143621435287566029273601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (658138942693117351644535395438773348150523523644296086941135143621435287566029273601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (658138942693117351644535395438773348150523523644296086941135143621435287566029273601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (127760476410126427114318124735448167671697225660368249298211862997487787031041 : Int) * 658138942693117351644535395438773348150523523644296086941135143621435287566029273601 = (127760476410126427114318124735448167671697225660368249298211862997487787031041 : Int) * 658138942693117351644535395438773348150523523644296086941135143621435287566029273601 := rfl
  have hBridge19 : (q11EdgeS003G001082F02LogP3 * (q11EdgeS003G001082F02LogY ^ 2)) = q11EdgeS003G001082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F02LogY ^ 2) 3 q11EdgeS003G001082F02LogP3 q11EdgeS003G001082F02LogP4 q11EdgeS003G001082F02LogP3_exact hBridge19
theorem q11EdgeS003G001082F02LogP5_exact : (q11EdgeS003G001082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G001082F02LogP5 := by
  have hBridge1 : q11EdgeS003G001082F02LogP5 = N3.frac (2415436658710683101306547991496731998464971344249358757341319458938813065148929589566065372088449) (592784700889372026564710620621976590581384047776462675011941735216127533386508990651450018996133222992001) := rfl
  have hBridge2 : q11EdgeS003G001082F02LogP4 = N3.frac (127760476410126427114318124735448167671697225660368249298211862997487787031041) (658138942693117351644535395438773348150523523644296086941135143621435287566029273601) := rfl
  have hBridge3 : q11EdgeS003G001082F02LogY = N3.frac (-4348100417) (30011637951) := rfl
  have hInt4 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4348100417 : Int) * (-4348100417 : Int) * (900698412501903478401 : Int) = (18905977236315573889 : Int) * 30011637951 * 30011637951 := rfl
  have hBridge8 : (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogY) = N3.frac (18905977236315573889) (900698412501903478401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F02LogY ^ 2) = (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogY) := pow_two q11EdgeS003G001082F02LogY
  have hBridge10 : (q11EdgeS003G001082F02LogY ^ 2) = N3.frac (18905977236315573889) (900698412501903478401) := hBridge9.trans hBridge8
  have hInt11 : (658138942693117351644535395438773348150523523644296086941135143621435287566029273601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (592784700889372026564710620621976590581384047776462675011941735216127533386508990651450018996133222992001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (127760476410126427114318124735448167671697225660368249298211862997487787031041 : Int) * (18905977236315573889 : Int) * (592784700889372026564710620621976590581384047776462675011941735216127533386508990651450018996133222992001 : Int) = (2415436658710683101306547991496731998464971344249358757341319458938813065148929589566065372088449 : Int) * 658138942693117351644535395438773348150523523644296086941135143621435287566029273601 * 900698412501903478401 := rfl
  have hBridge15 : (q11EdgeS003G001082F02LogP4 * (q11EdgeS003G001082F02LogY ^ 2)) = N3.frac (2415436658710683101306547991496731998464971344249358757341319458938813065148929589566065372088449) (592784700889372026564710620621976590581384047776462675011941735216127533386508990651450018996133222992001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (592784700889372026564710620621976590581384047776462675011941735216127533386508990651450018996133222992001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (592784700889372026564710620621976590581384047776462675011941735216127533386508990651450018996133222992001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2415436658710683101306547991496731998464971344249358757341319458938813065148929589566065372088449 : Int) * 592784700889372026564710620621976590581384047776462675011941735216127533386508990651450018996133222992001 = (2415436658710683101306547991496731998464971344249358757341319458938813065148929589566065372088449 : Int) * 592784700889372026564710620621976590581384047776462675011941735216127533386508990651450018996133222992001 := rfl
  have hBridge19 : (q11EdgeS003G001082F02LogP4 * (q11EdgeS003G001082F02LogY ^ 2)) = q11EdgeS003G001082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F02LogY ^ 2) 4 q11EdgeS003G001082F02LogP4 q11EdgeS003G001082F02LogP5 q11EdgeS003G001082F02LogP4_exact hBridge19
theorem q11EdgeS003G001082F02LogP6_exact : (q11EdgeS003G001082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G001082F02LogP6 := by
  have hBridge1 : q11EdgeS003G001082F02LogP6 = N3.frac (45666190485346324563333974177104625062213297825317029211270561501711444008613744822115913117558623644445147902908161) (533920239046473075323328849659123602643984301511183370816387788229729327228823756623400999181409383617893980190896290499270401) := rfl
  have hBridge2 : q11EdgeS003G001082F02LogP5 = N3.frac (2415436658710683101306547991496731998464971344249358757341319458938813065148929589566065372088449) (592784700889372026564710620621976590581384047776462675011941735216127533386508990651450018996133222992001) := rfl
  have hBridge3 : q11EdgeS003G001082F02LogY = N3.frac (-4348100417) (30011637951) := rfl
  have hInt4 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4348100417 : Int) * (-4348100417 : Int) * (900698412501903478401 : Int) = (18905977236315573889 : Int) * 30011637951 * 30011637951 := rfl
  have hBridge8 : (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogY) = N3.frac (18905977236315573889) (900698412501903478401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F02LogY ^ 2) = (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogY) := pow_two q11EdgeS003G001082F02LogY
  have hBridge10 : (q11EdgeS003G001082F02LogY ^ 2) = N3.frac (18905977236315573889) (900698412501903478401) := hBridge9.trans hBridge8
  have hInt11 : (592784700889372026564710620621976590581384047776462675011941735216127533386508990651450018996133222992001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (533920239046473075323328849659123602643984301511183370816387788229729327228823756623400999181409383617893980190896290499270401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2415436658710683101306547991496731998464971344249358757341319458938813065148929589566065372088449 : Int) * (18905977236315573889 : Int) * (533920239046473075323328849659123602643984301511183370816387788229729327228823756623400999181409383617893980190896290499270401 : Int) = (45666190485346324563333974177104625062213297825317029211270561501711444008613744822115913117558623644445147902908161 : Int) * 592784700889372026564710620621976590581384047776462675011941735216127533386508990651450018996133222992001 * 900698412501903478401 := rfl
  have hBridge15 : (q11EdgeS003G001082F02LogP5 * (q11EdgeS003G001082F02LogY ^ 2)) = N3.frac (45666190485346324563333974177104625062213297825317029211270561501711444008613744822115913117558623644445147902908161) (533920239046473075323328849659123602643984301511183370816387788229729327228823756623400999181409383617893980190896290499270401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (533920239046473075323328849659123602643984301511183370816387788229729327228823756623400999181409383617893980190896290499270401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (533920239046473075323328849659123602643984301511183370816387788229729327228823756623400999181409383617893980190896290499270401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45666190485346324563333974177104625062213297825317029211270561501711444008613744822115913117558623644445147902908161 : Int) * 533920239046473075323328849659123602643984301511183370816387788229729327228823756623400999181409383617893980190896290499270401 = (45666190485346324563333974177104625062213297825317029211270561501711444008613744822115913117558623644445147902908161 : Int) * 533920239046473075323328849659123602643984301511183370816387788229729327228823756623400999181409383617893980190896290499270401 := rfl
  have hBridge19 : (q11EdgeS003G001082F02LogP5 * (q11EdgeS003G001082F02LogY ^ 2)) = q11EdgeS003G001082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F02LogY ^ 2) 5 q11EdgeS003G001082F02LogP5 q11EdgeS003G001082F02LogP6 q11EdgeS003G001082F02LogP5_exact hBridge19
def q11EdgeS003G001082F02LogPositive : QI := ⟨((1744881869807 : Rat) / 549755813888), ((436220467459 : Rat) / 137438953472)⟩
theorem q11EdgeS003G001082F02LogPositive_exact : logPos q11EdgeS003G001082F02LogArgument q11EdgeS003G001082F02LogK = q11EdgeS003G001082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G001082F02LogArgument q11EdgeS003G001082F02LogK q11EdgeS003G001082F02LogDown q11EdgeS003G001082F02LogUp q11EdgeS003G001082F02LogY q11EdgeS003G001082F02LogH0 q11EdgeS003G001082F02LogP6 q11EdgeS003G001082F02LogPositive
    q11EdgeS003G001082F02LogDown_exact q11EdgeS003G001082F02LogUp_exact q11EdgeS003G001082F02LogY_exact q11EdgeS003G001082F02LogH0_exact q11EdgeS003G001082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F02LogDown = N3.frac (12831768767) (17179869184) := rfl
  have hBridge5 : q11EdgeS003G001082F02LogUp = N3.frac (821233201089) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G001082F02LogY = N3.frac (-4348100417) (30011637951) := rfl
  have hBridge7 : q11EdgeS003G001082F02LogH0 = N3.frac (229839347920871140194553693621709444030604641067476690850809616737884906206088367140037286168141685418981132) (228222109842408230227413588939460987373832858393938129879597568058209100353805961400808257313511290851920385) := rfl
  have hBridge8 : q11EdgeS003G001082F02LogP6 = N3.frac (45666190485346324563333974177104625062213297825317029211270561501711444008613744822115913117558623644445147902908161) (533920239046473075323328849659123602643984301511183370816387788229729327228823756623400999181409383617893980190896290499270401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt11 : (0 : Int) * 17179869184 < (12831768767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12831768766 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G001082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (30011637951 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30011637950 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-4348100417 : Int) * 1 < (0 : Int) * 30011637951 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4348100416 rfl
  have hBridge16 : q11EdgeS003G001082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G001082F02LogY) = N3.frac (4348100417) (30011637951) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-4348100417) (30011637951))
  have hInt18 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (228222109842408230227413588939460987373832858393938129879597568058209100353805961400808257313511290851920385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6849319333003709471527791026388641210152454037306322487040497434143053613271850518466538217264348761598492947696531135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-4348100417 : Int) * (229839347920871140194553693621709444030604641067476690850809616737884906206088367140037286168141685418981132 : Int) * (6849319333003709471527791026388641210152454037306322487040497434143053613271850518466538217264348761598492947696531135 : Int) = (-999364564537747887683204376365445073842310200587630724626185379325607540372698717100445221383245194485354679764332044 : Int) * 30011637951 * 228222109842408230227413588939460987373832858393938129879597568058209100353805961400808257313511290851920385 := rfl
  have hBridge22 : (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogH0) = N3.frac (-999364564537747887683204376365445073842310200587630724626185379325607540372698717100445221383245194485354679764332044) (6849319333003709471527791026388641210152454037306322487040497434143053613271850518466538217264348761598492947696531135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6849319333003709471527791026388641210152454037306322487040497434143053613271850518466538217264348761598492947696531135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6849319333003709471527791026388641210152454037306322487040497434143053613271850518466538217264348761598492947696531135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-999364564537747887683204376365445073842310200587630724626185379325607540372698717100445221383245194485354679764332044 : Int) * (6849319333003709471527791026388641210152454037306322487040497434143053613271850518466538217264348761598492947696531135 : Int) = (-1998729129075495775366408752730890147684620401175261449252370758651215080745397434200890442766490388970709359528664088 : Int) * 1 * 6849319333003709471527791026388641210152454037306322487040497434143053613271850518466538217264348761598492947696531135 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogH0)) = N3.frac (-1998729129075495775366408752730890147684620401175261449252370758651215080745397434200890442766490388970709359528664088) (6849319333003709471527791026388641210152454037306322487040497434143053613271850518466538217264348761598492947696531135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (533920239046473075323328849659123602643984301511183370816387788229729327228823756623400999181409383617893980190896290499270401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16023820908974123400073297700082927326510043205081257502513209597968295783518264715369249041724105791054304658591545336653024304462588351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4348100417 : Int) * (45666190485346324563333974177104625062213297825317029211270561501711444008613744822115913117558623644445147902908161 : Int) * (16023820908974123400073297700082927326510043205081257502513209597968295783518264715369249041724105791054304658591545336653024304462588351 : Int) = (198561181892135786223249796029735852085638291217206167870726709565415675907525575452973792648792421490358007330261650356803137 : Int) * 30011637951 * 533920239046473075323328849659123602643984301511183370816387788229729327228823756623400999181409383617893980190896290499270401 := rfl
  have hBridge32 : ((-q11EdgeS003G001082F02LogY) * q11EdgeS003G001082F02LogP6) = N3.frac (198561181892135786223249796029735852085638291217206167870726709565415675907525575452973792648792421490358007330261650356803137) (16023820908974123400073297700082927326510043205081257502513209597968295783518264715369249041724105791054304658591545336653024304462588351) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (30011637951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-4348100417 : Int) * (-4348100417 : Int) * (900698412501903478401 : Int) = (18905977236315573889 : Int) * 30011637951 * 30011637951 := rfl
  have hBridge37 : (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogY) = N3.frac (18905977236315573889) (900698412501903478401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G001082F02LogY ^ 2) = (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogY) := pow_two q11EdgeS003G001082F02LogY
  have hBridge39 : (q11EdgeS003G001082F02LogY ^ 2) = N3.frac (18905977236315573889) (900698412501903478401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 900698412501903478401 - (18905977236315573889 : Int) * 1) * (900698412501903478401 : Int) = (881792435265587904512 : Int) * 1 * 900698412501903478401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G001082F02LogY ^ 2)) = N3.frac (881792435265587904512) (900698412501903478401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (16023820908974123400073297700082927326510043205081257502513209597968295783518264715369249041724105791054304658591545336653024304462588351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (900698412501903478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15687475258600034306278022702847538012759678131702132557312406853107130841555064200582758472774331890631615993342695657301027133600038912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (881792435265587904512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (198561181892135786223249796029735852085638291217206167870726709565415675907525575452973792648792421490358007330261650356803137 : Int) * 900698412501903478401 * (15687475258600034306278022702847538012759678131702132557312406853107130841555064200582758472774331890631615993342695657301027133600038912 : Int) = (198561181892135786223249796029735852085638291217206167870726709565415675907525575452973792648792421490358007330261650356803137 : Int) * 16023820908974123400073297700082927326510043205081257502513209597968295783518264715369249041724105791054304658591545336653024304462588351 * (881792435265587904512 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G001082F02LogY) * q11EdgeS003G001082F02LogP6) / ((1 : Rat) - (q11EdgeS003G001082F02LogY ^ 2))) = N3.frac (198561181892135786223249796029735852085638291217206167870726709565415675907525575452973792648792421490358007330261650356803137) (15687475258600034306278022702847538012759678131702132557312406853107130841555064200582758472774331890631615993342695657301027133600038912) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15687475258600034306278022702847538012759678131702132557312406853107130841555064200582758472774331890631615993342695657301027133600038912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7843737629300017153139011351423769006379839065851066278656203426553565420777532100291379236387165945315807996671347828650513566800019456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (198561181892135786223249796029735852085638291217206167870726709565415675907525575452973792648792421490358007330261650356803137 : Int) * (7843737629300017153139011351423769006379839065851066278656203426553565420777532100291379236387165945315807996671347828650513566800019456 : Int) = (198561181892135786223249796029735852085638291217206167870726709565415675907525575452973792648792421490358007330261650356803137 : Int) * 1 * 15687475258600034306278022702847538012759678131702132557312406853107130841555064200582758472774331890631615993342695657301027133600038912 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G001082F02LogY) * q11EdgeS003G001082F02LogP6) / ((1 : Rat) - (q11EdgeS003G001082F02LogY ^ 2)))) = N3.frac (198561181892135786223249796029735852085638291217206167870726709565415675907525575452973792648792421490358007330261650356803137) (7843737629300017153139011351423769006379839065851066278656203426553565420777532100291379236387165945315807996671347828650513566800019456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G001082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G001082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G001082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G001082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((821233201089 : Int) * 17179869184 - (12831768767 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge71 : (q11EdgeS003G001082F02LogUp - q11EdgeS003G001082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (821233201088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12831768767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 17179869184 * (821233201088 : Int) = (1 : Int) * 1099511627776 * (12831768767 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G001082F02LogUp - q11EdgeS003G001082F02LogDown) / q11EdgeS003G001082F02LogDown) = N3.frac (1) (821233201088) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6849319333003709471527791026388641210152454037306322487040497434143053613271850518466538217264348761598492947696531135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7843737629300017153139011351423769006379839065851066278656203426553565420777532100291379236387165945315807996671347828650513566800019456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3019838987280506603958519370298151067456238040352660517282638319223122686999349858612181006009058888946586078718468914030447723218007490560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1998729129075495775366408752730890147684620401175261449252370758651215080745397434200890442766490388970709359528664088 : Int) * 7843737629300017153139011351423769006379839065851066278656203426553565420777532100291379236387165945315807996671347828650513566800019456 - (198561181892135786223249796029735852085638291217206167870726709565415675907525575452973792648792421490358007330261650356803137 : Int) * 6849319333003709471527791026388641210152454037306322487040497434143053613271850518466538217264348761598492947696531135) * (3019838987280506603958519370298151067456238040352660517282638319223122686999349858612181006009058888946586078718468914030447723218007490560 : Int) = (-881232113158320554863879420747430017809940156742488340166714080207492603481427798886666569666058705386494582451482659721139632952702990273 : Int) * 6849319333003709471527791026388641210152454037306322487040497434143053613271850518466538217264348761598492947696531135 * 7843737629300017153139011351423769006379839065851066278656203426553565420777532100291379236387165945315807996671347828650513566800019456 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082F02LogY) * q11EdgeS003G001082F02LogP6) / ((1 : Rat) - (q11EdgeS003G001082F02LogY ^ 2))))) = N3.frac (-881232113158320554863879420747430017809940156742488340166714080207492603481427798886666569666058705386494582451482659721139632952702990273) (3019838987280506603958519370298151067456238040352660517282638319223122686999349858612181006009058888946586078718468914030447723218007490560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G001082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3019838987280506603958519370298151067456238040352660517282638319223122686999349858612181006009058888946586078718468914030447723218007490560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (57598857637033588484926593213999768590092430884412012429859892258131459941851613209003086204701593188220712255830171852692560638771200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-881232113158320554863879420747430017809940156742488340166714080207492603481427798886666569666058705386494582451482659721139632952702990273 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 3019838987280506603958519370298151067456238040352660517282638319223122686999349858612181006009058888946586078718468914030447723218007490560) * (57598857637033588484926593213999768590092430884412012429859892258131459941851613209003086204701593188220712255830171852692560638771200000000000000000000 : Int) = (182814260210687597909426865775501077069671567796751711237958471587842459706385489328947264088627183710566826865848407055614198855849918573598003392013827 : Int) * 3019838987280506603958519370298151067456238040352660517282638319223122686999349858612181006009058888946586078718468914030447723218007490560 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082F02LogY) * q11EdgeS003G001082F02LogP6) / ((1 : Rat) - (q11EdgeS003G001082F02LogY ^ 2))))) + ((q11EdgeS003G001082F02LogK : Rat) * L2.lo)) = N3.frac (182814260210687597909426865775501077069671567796751711237958471587842459706385489328947264088627183710566826865848407055614198855849918573598003392013827) (57598857637033588484926593213999768590092430884412012429859892258131459941851613209003086204701593188220712255830171852692560638771200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6849319333003709471527791026388641210152454037306322487040497434143053613271850518466538217264348761598492947696531135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7843737629300017153139011351423769006379839065851066278656203426553565420777532100291379236387165945315807996671347828650513566800019456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1006612995760168867986173123432717022485412680117553505760879439741040895666449952870727002003019629648862026239489638010149241072669163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1998729129075495775366408752730890147684620401175261449252370758651215080745397434200890442766490388970709359528664088 : Int) * 7843737629300017153139011351423769006379839065851066278656203426553565420777532100291379236387165945315807996671347828650513566800019456 + (198561181892135786223249796029735852085638291217206167870726709565415675907525575452973792648792421490358007330261650356803137 : Int) * 6849319333003709471527791026388641210152454037306322487040497434143053613271850518466538217264348761598492947696531135) * (1006612995760168867986173123432717022485412680117553505760879439741040895666449952870727002003019629648862026239489638010149241072669163520 : Int) = (-293744037668476148268978288451842558289014516878848951976488443649011012372019242812623958855756295015641472634635664692279387392654858261 : Int) * 6849319333003709471527791026388641210152454037306322487040497434143053613271850518466538217264348761598492947696531135 * 7843737629300017153139011351423769006379839065851066278656203426553565420777532100291379236387165945315807996671347828650513566800019456 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082F02LogY) * q11EdgeS003G001082F02LogP6) / ((1 : Rat) - (q11EdgeS003G001082F02LogY ^ 2))))) = N3.frac (-293744037668476148268978288451842558289014516878848951976488443649011012372019242812623958855756295015641472634635664692279387392654858261) (1006612995760168867986173123432717022485412680117553505760879439741040895666449952870727002003019629648862026239489638010149241072669163520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1006612995760168867986173123432717022485412680117553505760879439741040895666449952870727002003019629648862026239489638010149241072669163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (821233201088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1006612995760168867986173123432717022485412680117553505760879439741040895666449952870727002003019629648862026239489638010149241072669163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-293744037668476148268978288451842558289014516878848951976488443649011012372019242812623958855756295015641472634635664692279387392654858261 : Int) * 821233201088 + (1 : Int) * 1006612995760168867986173123432717022485412680117553505760879439741040895666449952870727002003019629648862026239489638010149241072669163520) * (1006612995760168867986173123432717022485412680117553505760879439741040895666449952870727002003019629648862026239489638010149241072669163520 : Int) = (-293744037667250414830015310717388503888453621587870508090472867856683165692551895768683240958497360610912950946393846863394252402760243221 : Int) * 1006612995760168867986173123432717022485412680117553505760879439741040895666449952870727002003019629648862026239489638010149241072669163520 * 821233201088 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082F02LogY) * q11EdgeS003G001082F02LogP6) / ((1 : Rat) - (q11EdgeS003G001082F02LogY ^ 2))))) + ((q11EdgeS003G001082F02LogUp - q11EdgeS003G001082F02LogDown) / q11EdgeS003G001082F02LogDown)) = N3.frac (-293744037667250414830015310717388503888453621587870508090472867856683165692551895768683240958497360610912950946393846863394252402760243221) (1006612995760168867986173123432717022485412680117553505760879439741040895666449952870727002003019629648862026239489638010149241072669163520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G001082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1006612995760168867986173123432717022485412680117553505760879439741040895666449952870727002003019629648862026239489638010149241072669163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (19199619212344529494975531071333256196697476961470670809953297419377153313950537736334362068233864396073570751943390617564186879590400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-293744037667250414830015310717388503888453621587870508090472867856683165692551895768683240958497360610912950946393846863394252402760243221 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1006612995760168867986173123432717022485412680117553505760879439741040895666449952870727002003019629648862026239489638010149241072669163520) * (19199619212344529494975531071333256196697476961470670809953297419377153313950537736334362068233864396073570751943390617564186879590400000000000000000000 : Int) = (60938086737891306836844710947051098560554304647653603168393794899138648735328221932132992933116787352062115268876008208040081756029757284111068972621311 : Int) * 1006612995760168867986173123432717022485412680117553505760879439741040895666449952870727002003019629648862026239489638010149241072669163520 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082F02LogY) * q11EdgeS003G001082F02LogP6) / ((1 : Rat) - (q11EdgeS003G001082F02LogY ^ 2))))) + ((q11EdgeS003G001082F02LogUp - q11EdgeS003G001082F02LogDown) / q11EdgeS003G001082F02LogDown)) + ((q11EdgeS003G001082F02LogK : Rat) * L2.hi)) = N3.frac (60938086737891306836844710947051098560554304647653603168393794899138648735328221932132992933116787352062115268876008208040081756029757284111068972621311) (19199619212344529494975531071333256196697476961470670809953297419377153313950537736334362068233864396073570751943390617564186879590400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (57598857637033588484926593213999768590092430884412012429859892258131459941851613209003086204701593188220712255830171852692560638771200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3489763739614 : Int) * 57598857637033588484926593213999768590092430884412012429859892258131459941851613209003086204701593188220712255830171852692560638771200000000000000000000 ≤ (182814260210687597909426865775501077069671567796751711237958471587842459706385489328947264088627183710566826865848407055614198855849918573598003392013827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9610280725911399282266017424235796810922071789922689829739596918075693687795167961577737339101682179608026230337993658057241091479966616692363469258752 rfl
  have hInt115 : (182814260210687597909426865775501077069671567796751711237958471587842459706385489328947264088627183710566826865848407055614198855849918573598003392013827 : Int) * 1099511627776 < ((3489763739614 : Int)+1) * 57598857637033588484926593213999768590092430884412012429859892258131459941851613209003086204701593188220712255830171852692560638771200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47988576911122189202660575789763971779170359094489322600120295340055766254056445247425348865599911008612686025492178194635319547291233383307636530741247 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082F02LogY) * q11EdgeS003G001082F02LogP6) / ((1 : Rat) - (q11EdgeS003G001082F02LogY ^ 2))))) + ((q11EdgeS003G001082F02LogK : Rat) * L2.lo))) = N3.frac (3489763739614) 1099511627776 := root129_rdn_cert (3489763739614 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (19199619212344529494975531071333256196697476961470670809953297419377153313950537736334362068233864396073570751943390617564186879590400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3489763739672 : Int)-1) * 19199619212344529494975531071333256196697476961470670809953297419377153313950537736334362068233864396073570751943390617564186879590400000000000000000000 < (60938086737891306836844710947051098560554304647653603168393794899138648735328221932132992933116787352062115268876008208040081756029757284111068972621311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3323939874235468993158716467552447073161212944614733826493242823477788759720513106002869531860953395229362292956160424692445836395947266265635237134335 rfl
  have hInt119 : (60938086737891306836844710947051098560554304647653603168393794899138648735328221932132992933116787352062115268876008208040081756029757284111068972621311 : Int) * 1099511627776 ≤ (3489763739672 : Int) * 19199619212344529494975531071333256196697476961470670809953297419377153313950537736334362068233864396073570751943390617564186879590400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15875679338109060501816814603780809123536264016855936983460054595899364554230024630331492536372911000844208458987230192871741043194452733734364762865664 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082F02LogY) * q11EdgeS003G001082F02LogP6) / ((1 : Rat) - (q11EdgeS003G001082F02LogY ^ 2))))) + ((q11EdgeS003G001082F02LogUp - q11EdgeS003G001082F02LogDown) / q11EdgeS003G001082F02LogDown)) + ((q11EdgeS003G001082F02LogK : Rat) * L2.hi))) = N3.frac (3489763739672) 1099511627776 := root129_rup_cert (3489763739672 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G001082F02LogPositive.lo = N3.frac (1744881869807) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G001082F02LogPositive.hi = N3.frac (436220467459) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3489763739614 : Int) * 549755813888 = (1744881869807 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082F02LogY) * q11EdgeS003G001082F02LogP6) / ((1 : Rat) - (q11EdgeS003G001082F02LogY ^ 2))))) + ((q11EdgeS003G001082F02LogK : Rat) * L2.lo))) = q11EdgeS003G001082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3489763739672 : Int) * 137438953472 = (436220467459 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G001082F02LogY * q11EdgeS003G001082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082F02LogY) * q11EdgeS003G001082F02LogP6) / ((1 : Rat) - (q11EdgeS003G001082F02LogY ^ 2))))) + ((q11EdgeS003G001082F02LogUp - q11EdgeS003G001082F02LogDown) / q11EdgeS003G001082F02LogDown)) + ((q11EdgeS003G001082F02LogK : Rat) * L2.hi))) = q11EdgeS003G001082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G001082F02LogValue : QI := ⟨((1744881869807 : Rat) / 549755813888), ((436220467459 : Rat) / 137438953472)⟩
theorem q11EdgeS003G001082F02LogValue_exact : logI q11EdgeS003G001082F02LogArgument = q11EdgeS003G001082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G001082F02LogArgument q11EdgeS003G001082F02LogK q11EdgeS003G001082F02LogPositive q11EdgeS003G001082F02LogValue q11EdgeS003G001082F02LogK_exact q11EdgeS003G001082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F02LogArgument = N3.frac (608009895363176943926452883020176247558184921) (25438646296984620828154076727231648025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25438646296984620828154076727231648025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25438646296984620828154076727231648024999999 rfl
  have hInt7 : (0 : Int) * 25438646296984620828154076727231648025000000 < (608009895363176943926452883020176247558184921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 608009895363176943926452883020176247558184920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G001082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082F02LogPositive.lo = N3.frac (1744881869807) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G001082F02LogPositive.hi = N3.frac (436220467459) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G001082F02LogValue.lo = N3.frac (1744881869807) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G001082F02LogValue.hi = N3.frac (436220467459) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1744881869807 : Int) * 549755813888 = (1744881869807 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G001082F02LogPositive.lo = q11EdgeS003G001082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (436220467459 : Int) * 137438953472 = (436220467459 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G001082F02LogPositive.hi = q11EdgeS003G001082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G001082F02AtanMagnitude : Rat := ((24634624904000474434661 : Rat) / 1070117377850000000000)
def q11EdgeS003G001082F02AtanReduced : Rat := ((1070117377850000000000 : Rat) / 24634624904000474434661)
def q11EdgeS003G001082F02AtanRatio : Rat := ((1070117377850000000000 : Rat) / 24634624904000474434661)
def q11EdgeS003G001082F02AtanDown : Rat := ((47762306291 : Rat) / 1099511627776)
def q11EdgeS003G001082F02AtanUp : Rat := ((11940576573 : Rat) / 274877906944)
def q11EdgeS003G001082F02AtanIndex : Nat := 0
theorem q11EdgeS003G001082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G001082F02AtanArgument = q11EdgeS003G001082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G001082F02AtanArgument = N3.frac (24634624904000474434661) (1070117377850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt5 : (0 : Int) * 1070117377850000000000 ≤ (24634624904000474434661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24634624904000474434661 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G001082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G001082F02AtanMagnitude = N3.frac (24634624904000474434661) (1070117377850000000000) := rfl
  have hInt8 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24634624904000474434661 : Int) * 1070117377850000000000 = (24634624904000474434661 : Int) * 1070117377850000000000 := rfl
  have hBridge11 : q11EdgeS003G001082F02AtanArgument = q11EdgeS003G001082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G001082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G001082F02AtanMagnitude = q11EdgeS003G001082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G001082F02AtanMagnitude = N3.frac (24634624904000474434661) (1070117377850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt5 : (1 : Int) * 1070117377850000000000 < (24634624904000474434661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23564507526150474434660 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G001082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24634624904000474434661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24634624904000474434661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1070117377850000000000 * (24634624904000474434661 : Int) = (1070117377850000000000 : Int) * 1 * (24634624904000474434661 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G001082F02AtanMagnitude) = N3.frac (1070117377850000000000) (24634624904000474434661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G001082F02AtanReduced = N3.frac (1070117377850000000000) (24634624904000474434661) := rfl
  have hInt14 : (24634624904000474434661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24634624904000474434661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1070117377850000000000 : Int) * 24634624904000474434661 = (1070117377850000000000 : Int) * 24634624904000474434661 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G001082F02AtanMagnitude) = q11EdgeS003G001082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G001082F02AtanIndex_exact : atIdx q11EdgeS003G001082F02AtanReduced = q11EdgeS003G001082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G001082F02AtanReduced = N3.frac (1070117377850000000000) (24634624904000474434661) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24634624904000474434661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24634624904000474434660 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1070117377850000000000 : Int) * 8 < (1 : Int) * 24634624904000474434661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16073685881200474434660 rfl
  have hBridge13 : q11EdgeS003G001082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G001082F02AtanIndex]
theorem q11EdgeS003G001082F02AtanRatio_exact : (q11EdgeS003G001082F02AtanReduced - (q11EdgeS003G001082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G001082F02AtanReduced * ((q11EdgeS003G001082F02AtanIndex : Rat) / 4)) = q11EdgeS003G001082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G001082F02AtanReduced = N3.frac (1070117377850000000000) (24634624904000474434661) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G001082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G001082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G001082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G001082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24634624904000474434661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24634624904000474434661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1070117377850000000000 : Int) * 1 - (0 : Int) * 24634624904000474434661) * (24634624904000474434661 : Int) = (1070117377850000000000 : Int) * 24634624904000474434661 * 1 := rfl
  have hBridge16 : (q11EdgeS003G001082F02AtanReduced - ((q11EdgeS003G001082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1070117377850000000000) (24634624904000474434661) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24634624904000474434661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1070117377850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24634624904000474434661 * 1 := rfl
  have hBridge22 : (q11EdgeS003G001082F02AtanReduced * ((q11EdgeS003G001082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G001082F02AtanReduced * ((q11EdgeS003G001082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24634624904000474434661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24634624904000474434661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1070117377850000000000 : Int) * 1 * (24634624904000474434661 : Int) = (1070117377850000000000 : Int) * 24634624904000474434661 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G001082F02AtanReduced - ((q11EdgeS003G001082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082F02AtanReduced * ((q11EdgeS003G001082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1070117377850000000000) (24634624904000474434661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G001082F02AtanRatio = N3.frac (1070117377850000000000) (24634624904000474434661) := rfl
  have hInt35 : (24634624904000474434661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24634624904000474434661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1070117377850000000000 : Int) * 24634624904000474434661 = (1070117377850000000000 : Int) * 24634624904000474434661 := rfl
  have hBridge38 : ((q11EdgeS003G001082F02AtanReduced - ((q11EdgeS003G001082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082F02AtanReduced * ((q11EdgeS003G001082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G001082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G001082F02AtanDown_exact : rdn q11EdgeS003G001082F02AtanRatio = q11EdgeS003G001082F02AtanDown := by
  have hBridge1 : q11EdgeS003G001082F02AtanRatio = N3.frac (1070117377850000000000) (24634624904000474434661) := rfl
  have hInt2 : 0 < (24634624904000474434661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (47762306291 : Int) * 24634624904000474434661 ≤ (1070117377850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2471216004006251247649 rfl
  have hInt4 : (1070117377850000000000 : Int) * 1099511627776 < ((47762306291 : Int)+1) * 24634624904000474434661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22163408899994223187011 rfl
  have hBridge5 : (rdn q11EdgeS003G001082F02AtanRatio) = N3.frac (47762306291) 1099511627776 := root129_rdn_cert (47762306291 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082F02AtanDown = N3.frac (47762306291) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47762306291 : Int) * 1099511627776 = (47762306291 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G001082F02AtanRatio) = q11EdgeS003G001082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G001082F02AtanUp_exact : rup q11EdgeS003G001082F02AtanRatio = q11EdgeS003G001082F02AtanUp := by
  have hBridge1 : q11EdgeS003G001082F02AtanRatio = N3.frac (1070117377850000000000) (24634624904000474434661) := rfl
  have hInt2 : 0 < (24634624904000474434661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((47762306292 : Int)-1) * 24634624904000474434661 < (1070117377850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2471216004006251247648 rfl
  have hInt4 : (1070117377850000000000 : Int) * 1099511627776 ≤ (47762306292 : Int) * 24634624904000474434661 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22163408899994223187012 rfl
  have hBridge5 : (rup q11EdgeS003G001082F02AtanRatio) = N3.frac (47762306292) 1099511627776 := root129_rup_cert (47762306292 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082F02AtanUp = N3.frac (11940576573) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47762306292 : Int) * 274877906944 = (11940576573 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G001082F02AtanRatio) = q11EdgeS003G001082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G001082F02AtanH0 : Rat := ((1277410604102013601219914743896179654249252866276057312995336645501896223916765732337854395595295738981711603697666300296619 : Rat) / (495 * 2 ^ 400))
def q11EdgeS003G001082F02AtanH1 : Rat := ((352039368721358566216378914231843751171610096301460864755065525178532882291848103624125576658038221 : Rat) / (495 * 2 ^ 320))
def q11EdgeS003G001082F02AtanH2 : Rat := ((174682441143525643078855703532811547899216799839307280300582773363265093499 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G001082F02AtanH3 : Rat := ((144476635700826910464702166076853292918045467924655 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G001082F02AtanH4 : Rat := ((13277652874640803238177807 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G001082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082F02AtanP1 : Rat := ((2281237902235298176681 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G001082F02AtanP2 : Rat := ((5204046366594903841887744758473403092175761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G001082F02AtanP3 : Rat := ((11871667816466183945582902352874071047543252111515525940483629241 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G001082F02AtanP4 : Rat := ((27082098585669620309344623961630920954055844478619327323220157772503248065736915929121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G001082F02AtanP5 : Rat := ((61780709765702500317529071495452207819799531652804015297144857408494730383082404845116507090896356331027401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G001082F02AtanP6 : Rat := ((140936496744518971742442201916090811174198272131799944282477172245097493090513106381924198090233121541540685940389920322750236081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G001082F02AtanH6_exact : hsum (-q11EdgeS003G001082F02AtanDown ^ 2) 6 0 = q11EdgeS003G001082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G001082F02AtanDown = N3.frac (47762306291) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47762306291 : Int) * (47762306291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2281237902235298176681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanDown) = N3.frac (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F02AtanDown ^ 2) = (q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanDown) := pow_two q11EdgeS003G001082F02AtanDown
  have hBridge8 : (q11EdgeS003G001082F02AtanDown ^ 2) = N3.frac (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F02AtanDown ^ 2)) = N3.frac (-2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G001082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G001082F02AtanH5_exact : hsum (-q11EdgeS003G001082F02AtanDown ^ 2) 5 1 = q11EdgeS003G001082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G001082F02AtanDown = N3.frac (47762306291) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47762306291 : Int) * (47762306291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2281237902235298176681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanDown) = N3.frac (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F02AtanDown ^ 2) = (q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanDown) := pow_two q11EdgeS003G001082F02AtanDown
  have hBridge8 : (q11EdgeS003G001082F02AtanDown ^ 2) = N3.frac (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F02AtanDown ^ 2)) = N3.frac (-2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2281237902235298176681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082F02AtanDown ^ 2)) * q11EdgeS003G001082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082F02AtanDown ^ 2)) * q11EdgeS003G001082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082F02AtanDown ^ 2)) * q11EdgeS003G001082F02AtanH6)) = q11EdgeS003G001082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082F02AtanDown ^ 2) 5 0 q11EdgeS003G001082F02AtanH6 q11EdgeS003G001082F02AtanH5 q11EdgeS003G001082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7f5509aa8a4d188c : q11EdgeS003G001082F02AtanH4 = N3.frac (13277652874640803238177807) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G001082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F02AtanH4_exact : hsum (-q11EdgeS003G001082F02AtanDown ^ 2) 4 2 = q11EdgeS003G001082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G001082F02AtanDown = N3.frac (47762306291) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47762306291 : Int) * (47762306291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2281237902235298176681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanDown) = N3.frac (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F02AtanDown ^ 2) = (q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanDown) := pow_two q11EdgeS003G001082F02AtanDown
  have hBridge8 : (q11EdgeS003G001082F02AtanDown ^ 2) = N3.frac (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F02AtanDown ^ 2)) = N3.frac (-2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F02AtanH4 = N3.frac (13277652874640803238177807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7f5509aa8a4d188c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2281237902235298176681 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2281237902235298176681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082F02AtanDown ^ 2)) * q11EdgeS003G001082F02AtanH5) = N3.frac (-2281237902235298176681) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2281237902235298176681 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13277652874640803238177807 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082F02AtanDown ^ 2)) * q11EdgeS003G001082F02AtanH5)) = N3.frac (13277652874640803238177807) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13277652874640803238177807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13277652874640803238177807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082F02AtanDown ^ 2)) * q11EdgeS003G001082F02AtanH5)) = q11EdgeS003G001082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082F02AtanDown ^ 2) 4 1 q11EdgeS003G001082F02AtanH5 q11EdgeS003G001082F02AtanH4 q11EdgeS003G001082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_749d92cb5cb241ba : q11EdgeS003G001082F02AtanH3 = N3.frac (144476635700826910464702166076853292918045467924655) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G001082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F02AtanH3_exact : hsum (-q11EdgeS003G001082F02AtanDown ^ 2) 3 3 = q11EdgeS003G001082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G001082F02AtanDown = N3.frac (47762306291) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47762306291 : Int) * (47762306291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2281237902235298176681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanDown) = N3.frac (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F02AtanDown ^ 2) = (q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanDown) := pow_two q11EdgeS003G001082F02AtanDown
  have hBridge8 : (q11EdgeS003G001082F02AtanDown ^ 2) = N3.frac (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F02AtanDown ^ 2)) = N3.frac (-2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F02AtanH3 = N3.frac (144476635700826910464702166076853292918045467924655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_749d92cb5cb241ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082F02AtanH4 = N3.frac (13277652874640803238177807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7f5509aa8a4d188c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2281237902235298176681 : Int) * (13277652874640803238177807 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-30289484990354062494661766008389432555979118567 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082F02AtanDown ^ 2)) * q11EdgeS003G001082F02AtanH4) = N3.frac (-30289484990354062494661766008389432555979118567) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-30289484990354062494661766008389432555979118567 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144476635700826910464702166076853292918045467924655 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082F02AtanDown ^ 2)) * q11EdgeS003G001082F02AtanH4)) = N3.frac (144476635700826910464702166076853292918045467924655) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144476635700826910464702166076853292918045467924655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144476635700826910464702166076853292918045467924655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082F02AtanDown ^ 2)) * q11EdgeS003G001082F02AtanH4)) = q11EdgeS003G001082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082F02AtanDown ^ 2) 3 2 q11EdgeS003G001082F02AtanH4 q11EdgeS003G001082F02AtanH3 q11EdgeS003G001082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7b0c794ec5512e3a : q11EdgeS003G001082F02AtanH2 = N3.frac (174682441143525643078855703532811547899216799839307280300582773363265093499) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G001082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F02AtanH2_exact : hsum (-q11EdgeS003G001082F02AtanDown ^ 2) 2 4 = q11EdgeS003G001082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G001082F02AtanDown = N3.frac (47762306291) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47762306291 : Int) * (47762306291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2281237902235298176681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanDown) = N3.frac (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F02AtanDown ^ 2) = (q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanDown) := pow_two q11EdgeS003G001082F02AtanDown
  have hBridge8 : (q11EdgeS003G001082F02AtanDown ^ 2) = N3.frac (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F02AtanDown ^ 2)) = N3.frac (-2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F02AtanH2 = N3.frac (174682441143525643078855703532811547899216799839307280300582773363265093499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7b0c794ec5512e3a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082F02AtanH3 = N3.frac (144476635700826910464702166076853292918045467924655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_749d92cb5cb241ba
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2281237902235298176681 : Int) * (144476635700826910464702166076853292918045467924655 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-47083653906881109978149808147477033540821190275799310691248112940852865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082F02AtanDown ^ 2)) * q11EdgeS003G001082F02AtanH3) = N3.frac (-47083653906881109978149808147477033540821190275799310691248112940852865) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-47083653906881109978149808147477033540821190275799310691248112940852865 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174682441143525643078855703532811547899216799839307280300582773363265093499 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082F02AtanDown ^ 2)) * q11EdgeS003G001082F02AtanH3)) = N3.frac (174682441143525643078855703532811547899216799839307280300582773363265093499) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174682441143525643078855703532811547899216799839307280300582773363265093499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174682441143525643078855703532811547899216799839307280300582773363265093499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082F02AtanDown ^ 2)) * q11EdgeS003G001082F02AtanH3)) = q11EdgeS003G001082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082F02AtanDown ^ 2) 2 3 q11EdgeS003G001082F02AtanH3 q11EdgeS003G001082F02AtanH2 q11EdgeS003G001082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dbc86ba8357e4735 : q11EdgeS003G001082F02AtanH1 = N3.frac (352039368721358566216378914231843751171610096301460864755065525178532882291848103624125576658038221) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G001082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F02AtanH1_exact : hsum (-q11EdgeS003G001082F02AtanDown ^ 2) 1 5 = q11EdgeS003G001082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G001082F02AtanDown = N3.frac (47762306291) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47762306291 : Int) * (47762306291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2281237902235298176681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanDown) = N3.frac (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F02AtanDown ^ 2) = (q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanDown) := pow_two q11EdgeS003G001082F02AtanDown
  have hBridge8 : (q11EdgeS003G001082F02AtanDown ^ 2) = N3.frac (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F02AtanDown ^ 2)) = N3.frac (-2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F02AtanH1 = N3.frac (352039368721358566216378914231843751171610096301460864755065525178532882291848103624125576658038221) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dbc86ba8357e4735
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082F02AtanH2 = N3.frac (174682441143525643078855703532811547899216799839307280300582773363265093499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7b0c794ec5512e3a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2281237902235298176681 : Int) * (174682441143525643078855703532811547899216799839307280300582773363265093499 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-398492205591597378799667286132347737836149887386842286196340112133372461957587129663167686496819 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082F02AtanDown ^ 2)) * q11EdgeS003G001082F02AtanH2) = N3.frac (-398492205591597378799667286132347737836149887386842286196340112133372461957587129663167686496819) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-398492205591597378799667286132347737836149887386842286196340112133372461957587129663167686496819 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352039368721358566216378914231843751171610096301460864755065525178532882291848103624125576658038221 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082F02AtanDown ^ 2)) * q11EdgeS003G001082F02AtanH2)) = N3.frac (352039368721358566216378914231843751171610096301460864755065525178532882291848103624125576658038221) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352039368721358566216378914231843751171610096301460864755065525178532882291848103624125576658038221 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352039368721358566216378914231843751171610096301460864755065525178532882291848103624125576658038221 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082F02AtanDown ^ 2)) * q11EdgeS003G001082F02AtanH2)) = q11EdgeS003G001082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082F02AtanDown ^ 2) 1 4 q11EdgeS003G001082F02AtanH2 q11EdgeS003G001082F02AtanH1 q11EdgeS003G001082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1f56c953d4a761a3 : q11EdgeS003G001082F02AtanH0 = N3.frac (1277410604102013601219914743896179654249252866276057312995336645501896223916765732337854395595295738981711603697666300296619) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G001082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F02AtanH0_exact : hsum (-q11EdgeS003G001082F02AtanDown ^ 2) 0 6 = q11EdgeS003G001082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G001082F02AtanDown = N3.frac (47762306291) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47762306291 : Int) * (47762306291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2281237902235298176681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanDown) = N3.frac (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F02AtanDown ^ 2) = (q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanDown) := pow_two q11EdgeS003G001082F02AtanDown
  have hBridge8 : (q11EdgeS003G001082F02AtanDown ^ 2) = N3.frac (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F02AtanDown ^ 2)) = N3.frac (-2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F02AtanH0 = N3.frac (1277410604102013601219914743896179654249252866276057312995336645501896223916765732337854395595295738981711603697666300296619) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1f56c953d4a761a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082F02AtanH1 = N3.frac (352039368721358566216378914231843751171610096301460864755065525178532882291848103624125576658038221) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dbc86ba8357e4735
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2281237902235298176681 : Int) * (352039368721358566216378914231843751171610096301460864755065525178532882291848103624125576658038221 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-803085551006150659765246245311223543951501174408325855839735985724348981570659003820054278372487579060466428843708924501 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082F02AtanDown ^ 2)) * q11EdgeS003G001082F02AtanH1) = N3.frac (-803085551006150659765246245311223543951501174408325855839735985724348981570659003820054278372487579060466428843708924501) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-803085551006150659765246245311223543951501174408325855839735985724348981570659003820054278372487579060466428843708924501 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277410604102013601219914743896179654249252866276057312995336645501896223916765732337854395595295738981711603697666300296619 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082F02AtanDown ^ 2)) * q11EdgeS003G001082F02AtanH1)) = N3.frac (1277410604102013601219914743896179654249252866276057312995336645501896223916765732337854395595295738981711603697666300296619) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277410604102013601219914743896179654249252866276057312995336645501896223916765732337854395595295738981711603697666300296619 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277410604102013601219914743896179654249252866276057312995336645501896223916765732337854395595295738981711603697666300296619 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082F02AtanDown ^ 2)) * q11EdgeS003G001082F02AtanH1)) = q11EdgeS003G001082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082F02AtanDown ^ 2) 0 5 q11EdgeS003G001082F02AtanH1 q11EdgeS003G001082F02AtanH0 q11EdgeS003G001082F02AtanH1_exact hBridge33
theorem q11EdgeS003G001082F02AtanP0_exact : (q11EdgeS003G001082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G001082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G001082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_439aa43f9c1a3f45 : q11EdgeS003G001082F02AtanP1 = N3.frac (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G001082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F02AtanP1_exact : (q11EdgeS003G001082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G001082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G001082F02AtanP1 = N3.frac (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_439aa43f9c1a3f45
  have hBridge2 : q11EdgeS003G001082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082F02AtanDown = N3.frac (47762306291) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47762306291 : Int) * (47762306291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2281237902235298176681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanDown) = N3.frac (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F02AtanDown ^ 2) = (q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanDown) := pow_two q11EdgeS003G001082F02AtanDown
  have hBridge10 : (q11EdgeS003G001082F02AtanDown ^ 2) = N3.frac (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2281237902235298176681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2281237902235298176681 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F02AtanP0 * (q11EdgeS003G001082F02AtanDown ^ 2)) = N3.frac (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2281237902235298176681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2281237902235298176681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082F02AtanP0 * (q11EdgeS003G001082F02AtanDown ^ 2)) = q11EdgeS003G001082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F02AtanDown ^ 2) 0 q11EdgeS003G001082F02AtanP0 q11EdgeS003G001082F02AtanP1 q11EdgeS003G001082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_84e53587ec0b05f8 : q11EdgeS003G001082F02AtanP2 = N3.frac (5204046366594903841887744758473403092175761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G001082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F02AtanP2_exact : (q11EdgeS003G001082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G001082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G001082F02AtanP2 = N3.frac (5204046366594903841887744758473403092175761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_84e53587ec0b05f8
  have hBridge2 : q11EdgeS003G001082F02AtanP1 = N3.frac (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_439aa43f9c1a3f45
  have hBridge3 : q11EdgeS003G001082F02AtanDown = N3.frac (47762306291) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47762306291 : Int) * (47762306291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2281237902235298176681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanDown) = N3.frac (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F02AtanDown ^ 2) = (q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanDown) := pow_two q11EdgeS003G001082F02AtanDown
  have hBridge10 : (q11EdgeS003G001082F02AtanDown ^ 2) = N3.frac (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2281237902235298176681 : Int) * (2281237902235298176681 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5204046366594903841887744758473403092175761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F02AtanP1 * (q11EdgeS003G001082F02AtanDown ^ 2)) = N3.frac (5204046366594903841887744758473403092175761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5204046366594903841887744758473403092175761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5204046366594903841887744758473403092175761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082F02AtanP1 * (q11EdgeS003G001082F02AtanDown ^ 2)) = q11EdgeS003G001082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F02AtanDown ^ 2) 1 q11EdgeS003G001082F02AtanP1 q11EdgeS003G001082F02AtanP2 q11EdgeS003G001082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_83846d19e9ab95b6 : q11EdgeS003G001082F02AtanP3 = N3.frac (11871667816466183945582902352874071047543252111515525940483629241) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G001082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F02AtanP3_exact : (q11EdgeS003G001082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G001082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G001082F02AtanP3 = N3.frac (11871667816466183945582902352874071047543252111515525940483629241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_83846d19e9ab95b6
  have hBridge2 : q11EdgeS003G001082F02AtanP2 = N3.frac (5204046366594903841887744758473403092175761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_84e53587ec0b05f8
  have hBridge3 : q11EdgeS003G001082F02AtanDown = N3.frac (47762306291) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47762306291 : Int) * (47762306291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2281237902235298176681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanDown) = N3.frac (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F02AtanDown ^ 2) = (q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanDown) := pow_two q11EdgeS003G001082F02AtanDown
  have hBridge10 : (q11EdgeS003G001082F02AtanDown ^ 2) = N3.frac (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5204046366594903841887744758473403092175761 : Int) * (2281237902235298176681 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (11871667816466183945582902352874071047543252111515525940483629241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F02AtanP2 * (q11EdgeS003G001082F02AtanDown ^ 2)) = N3.frac (11871667816466183945582902352874071047543252111515525940483629241) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11871667816466183945582902352874071047543252111515525940483629241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (11871667816466183945582902352874071047543252111515525940483629241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082F02AtanP2 * (q11EdgeS003G001082F02AtanDown ^ 2)) = q11EdgeS003G001082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F02AtanDown ^ 2) 2 q11EdgeS003G001082F02AtanP2 q11EdgeS003G001082F02AtanP3 q11EdgeS003G001082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3d3463f0ea5a6bd3 : q11EdgeS003G001082F02AtanP4 = N3.frac (27082098585669620309344623961630920954055844478619327323220157772503248065736915929121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G001082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F02AtanP4_exact : (q11EdgeS003G001082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G001082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G001082F02AtanP4 = N3.frac (27082098585669620309344623961630920954055844478619327323220157772503248065736915929121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3d3463f0ea5a6bd3
  have hBridge2 : q11EdgeS003G001082F02AtanP3 = N3.frac (11871667816466183945582902352874071047543252111515525940483629241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_83846d19e9ab95b6
  have hBridge3 : q11EdgeS003G001082F02AtanDown = N3.frac (47762306291) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47762306291 : Int) * (47762306291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2281237902235298176681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanDown) = N3.frac (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F02AtanDown ^ 2) = (q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanDown) := pow_two q11EdgeS003G001082F02AtanDown
  have hBridge10 : (q11EdgeS003G001082F02AtanDown ^ 2) = N3.frac (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11871667816466183945582902352874071047543252111515525940483629241 : Int) * (2281237902235298176681 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (27082098585669620309344623961630920954055844478619327323220157772503248065736915929121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F02AtanP3 * (q11EdgeS003G001082F02AtanDown ^ 2)) = N3.frac (27082098585669620309344623961630920954055844478619327323220157772503248065736915929121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27082098585669620309344623961630920954055844478619327323220157772503248065736915929121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (27082098585669620309344623961630920954055844478619327323220157772503248065736915929121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082F02AtanP3 * (q11EdgeS003G001082F02AtanDown ^ 2)) = q11EdgeS003G001082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F02AtanDown ^ 2) 3 q11EdgeS003G001082F02AtanP3 q11EdgeS003G001082F02AtanP4 q11EdgeS003G001082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_23afbfea097acd7f : q11EdgeS003G001082F02AtanP5 = N3.frac (61780709765702500317529071495452207819799531652804015297144857408494730383082404845116507090896356331027401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G001082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F02AtanP5_exact : (q11EdgeS003G001082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G001082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G001082F02AtanP5 = N3.frac (61780709765702500317529071495452207819799531652804015297144857408494730383082404845116507090896356331027401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_23afbfea097acd7f
  have hBridge2 : q11EdgeS003G001082F02AtanP4 = N3.frac (27082098585669620309344623961630920954055844478619327323220157772503248065736915929121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3d3463f0ea5a6bd3
  have hBridge3 : q11EdgeS003G001082F02AtanDown = N3.frac (47762306291) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47762306291 : Int) * (47762306291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2281237902235298176681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanDown) = N3.frac (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F02AtanDown ^ 2) = (q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanDown) := pow_two q11EdgeS003G001082F02AtanDown
  have hBridge10 : (q11EdgeS003G001082F02AtanDown ^ 2) = N3.frac (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27082098585669620309344623961630920954055844478619327323220157772503248065736915929121 : Int) * (2281237902235298176681 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (61780709765702500317529071495452207819799531652804015297144857408494730383082404845116507090896356331027401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F02AtanP4 * (q11EdgeS003G001082F02AtanDown ^ 2)) = N3.frac (61780709765702500317529071495452207819799531652804015297144857408494730383082404845116507090896356331027401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61780709765702500317529071495452207819799531652804015297144857408494730383082404845116507090896356331027401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (61780709765702500317529071495452207819799531652804015297144857408494730383082404845116507090896356331027401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082F02AtanP4 * (q11EdgeS003G001082F02AtanDown ^ 2)) = q11EdgeS003G001082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F02AtanDown ^ 2) 4 q11EdgeS003G001082F02AtanP4 q11EdgeS003G001082F02AtanP5 q11EdgeS003G001082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_88051b70c622ead5 : q11EdgeS003G001082F02AtanP6 = N3.frac (140936496744518971742442201916090811174198272131799944282477172245097493090513106381924198090233121541540685940389920322750236081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G001082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F02AtanP6_exact : (q11EdgeS003G001082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G001082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G001082F02AtanP6 = N3.frac (140936496744518971742442201916090811174198272131799944282477172245097493090513106381924198090233121541540685940389920322750236081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_88051b70c622ead5
  have hBridge2 : q11EdgeS003G001082F02AtanP5 = N3.frac (61780709765702500317529071495452207819799531652804015297144857408494730383082404845116507090896356331027401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_23afbfea097acd7f
  have hBridge3 : q11EdgeS003G001082F02AtanDown = N3.frac (47762306291) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47762306291 : Int) * (47762306291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2281237902235298176681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanDown) = N3.frac (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F02AtanDown ^ 2) = (q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanDown) := pow_two q11EdgeS003G001082F02AtanDown
  have hBridge10 : (q11EdgeS003G001082F02AtanDown ^ 2) = N3.frac (2281237902235298176681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61780709765702500317529071495452207819799531652804015297144857408494730383082404845116507090896356331027401 : Int) * (2281237902235298176681 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (140936496744518971742442201916090811174198272131799944282477172245097493090513106381924198090233121541540685940389920322750236081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F02AtanP5 * (q11EdgeS003G001082F02AtanDown ^ 2)) = N3.frac (140936496744518971742442201916090811174198272131799944282477172245097493090513106381924198090233121541540685940389920322750236081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (140936496744518971742442201916090811174198272131799944282477172245097493090513106381924198090233121541540685940389920322750236081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (140936496744518971742442201916090811174198272131799944282477172245097493090513106381924198090233121541540685940389920322750236081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082F02AtanP5 * (q11EdgeS003G001082F02AtanDown ^ 2)) = q11EdgeS003G001082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F02AtanDown ^ 2) 5 q11EdgeS003G001082F02AtanP5 q11EdgeS003G001082F02AtanP6 q11EdgeS003G001082F02AtanP5_exact hBridge19
def q11EdgeS003G001082F02AtanSeries : QI := ⟨((958867970169629366747386216155813151930845676820910820087215602570647902030832286558723495931363194870906547637146544188908146122477761431098781228072009139507 : Rat) / (6435 * 2 ^ 520)), ((958867970189717825332807230006070838889234130156391489761240889549205052422866389434080169960727106273817189850528921084169756444719304154634529025366657137357 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G001082F02AtanShifted : QI := ⟨((958867970169629366747386216155813151930845676820910820087215602570647902030832286558723495931363194870906547637146544188908146122477761431098781228072009139507 : Rat) / (6435 * 2 ^ 520)), ((958867970189717825332807230006070838889234130156391489761240889549205052422866389434080169960727106273817189850528921084169756444719304154634529025366657137357 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G001082F02AtanPositive : QI := ⟨((643464558550409359281005055316607297220251166512407841805890508877580442929141759803822802713744248119921591802383274665979158682648809399341993999167618987874955945506906151 : Rat) / (122737884521484375 * 2 ^ 520)), ((643464558550792516223293615157908430771813662362793556967344658645830194519215679744294530084812701014922666029383006245730342473461339745777692466026293790753999232405200857 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS003G001082F02AtanValue : QI := ⟨((1679376528341 : Rat) / 1099511627776), ((1679376528343 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_acdb724ded4e8570 : q11EdgeS003G001082F02AtanSeries.lo = N3.frac (958867970169629366747386216155813151930845676820910820087215602570647902030832286558723495931363194870906547637146544188908146122477761431098781228072009139507) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e9bbae5305509ac6 : q11EdgeS003G001082F02AtanSeries.hi = N3.frac (958867970189717825332807230006070838889234130156391489761240889549205052422866389434080169960727106273817189850528921084169756444719304154634529025366657137357) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F02AtanSeries_exact : atser q11EdgeS003G001082F02AtanRatio = q11EdgeS003G001082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G001082F02AtanRatio q11EdgeS003G001082F02AtanDown q11EdgeS003G001082F02AtanUp q11EdgeS003G001082F02AtanH0 q11EdgeS003G001082F02AtanP6 q11EdgeS003G001082F02AtanSeries
    q11EdgeS003G001082F02AtanDown_exact q11EdgeS003G001082F02AtanUp_exact q11EdgeS003G001082F02AtanH0_exact q11EdgeS003G001082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F02AtanDown = N3.frac (47762306291) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G001082F02AtanUp = N3.frac (11940576573) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G001082F02AtanH0 = N3.frac (1277410604102013601219914743896179654249252866276057312995336645501896223916765732337854395595295738981711603697666300296619) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1f56c953d4a761a3
  have hBridge7 : q11EdgeS003G001082F02AtanP6 = N3.frac (140936496744518971742442201916090811174198272131799944282477172245097493090513106381924198090233121541540685940389920322750236081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_88051b70c622ead5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (47762306291 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47762306291 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G001082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (47762306291 : Int) * (1277410604102013601219914743896179654249252866276057312995336645501896223916765732337854395595295738981711603697666300296619 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (61012076532491714631313499246876155351015295056986713943153723517118054868008884598013525136183196363971698063236745996675900829730129 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanH0) = N3.frac (61012076532491714631313499246876155351015295056986713943153723517118054868008884598013525136183196363971698063236745996675900829730129) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (47762306291 : Int) * (140936496744518971742442201916090811174198272131799944282477172245097493090513106381924198090233121541540685940389920322750236081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6731452125092239503822898412280796404672703229921998459956408924985910588145343173363330375130271606660096321923140742424282351193281485571 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanP6) = N3.frac (6731452125092239503822898412280796404672703229921998459956408924985910588145343173363330375130271606660096321923140742424282351193281485571) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6731452125092239503822898412280796404672703229921998459956408924985910588145343173363330375130271606660096321923140742424282351193281485571 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (6731452125092239503822898412280796404672703229921998459956408924985910588145343173363330375130271606660096321923140742424282351193281485571 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanP6) / (13 : Rat)) = N3.frac (6731452125092239503822898412280796404672703229921998459956408924985910588145343173363330375130271606660096321923140742424282351193281485571) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((61012076532491714631313499246876155351015295056986713943153723517118054868008884598013525136183196363971698063236745996675900829730129 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (6731452125092239503822898412280796404672703229921998459956408924985910588145343173363330375130271606660096321923140742424282351193281485571 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (958867970169629366747386216155813151930845676820910820087215602570647902030832286558723495931363194870906547637146544188908146122477761431098781228072009139507 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanH0) - ((q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanP6) / (13 : Rat))) = N3.frac (958867970169629366747386216155813151930845676820910820087215602570647902030832286558723495931363194870906547637146544188908146122477761431098781228072009139507) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((61012076532491714631313499246876155351015295056986713943153723517118054868008884598013525136183196363971698063236745996675900829730129 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (6731452125092239503822898412280796404672703229921998459956408924985910588145343173363330375130271606660096321923140742424282351193281485571 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (958867970169629373411523819997130260715515104978899260713191800193426377387677122294774978195252936500603619016115434782403504826387096431138308909420679854797 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanH0) + ((q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanP6) / (13 : Rat))) = N3.frac (958867970169629373411523819997130260715515104978899260713191800193426377387677122294774978195252936500603619016115434782403504826387096431138308909420679854797) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11940576573 : Int) * 1099511627776 - (47762306291 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G001082F02AtanUp - q11EdgeS003G001082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((958867970169629373411523819997130260715515104978899260713191800193426377387677122294774978195252936500603619016115434782403504826387096431138308909420679854797 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (958867970189717825332807230006070838889234130156391489761240889549205052422866389434080169960727106273817189850528921084169756444719304154634529025366657137357 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanH0) + ((q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G001082F02AtanUp - q11EdgeS003G001082F02AtanDown)) = N3.frac (958867970189717825332807230006070838889234130156391489761240889549205052422866389434080169960727106273817189850528921084169756444719304154634529025366657137357) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G001082F02AtanSeries.lo = N3.frac (958867970169629366747386216155813151930845676820910820087215602570647902030832286558723495931363194870906547637146544188908146122477761431098781228072009139507) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acdb724ded4e8570
  have hBridge52 : q11EdgeS003G001082F02AtanSeries.hi = N3.frac (958867970189717825332807230006070838889234130156391489761240889549205052422866389434080169960727106273817189850528921084169756444719304154634529025366657137357) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9bbae5305509ac6
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (958867970169629366747386216155813151930845676820910820087215602570647902030832286558723495931363194870906547637146544188908146122477761431098781228072009139507 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (958867970169629366747386216155813151930845676820910820087215602570647902030832286558723495931363194870906547637146544188908146122477761431098781228072009139507 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanH0) - ((q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanP6) / (13 : Rat))) = q11EdgeS003G001082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (958867970189717825332807230006070838889234130156391489761240889549205052422866389434080169960727106273817189850528921084169756444719304154634529025366657137357 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (958867970189717825332807230006070838889234130156391489761240889549205052422866389434080169960727106273817189850528921084169756444719304154634529025366657137357 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanH0) + ((q11EdgeS003G001082F02AtanDown * q11EdgeS003G001082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G001082F02AtanUp - q11EdgeS003G001082F02AtanDown)) = q11EdgeS003G001082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ef6ed4900e589400 : q11EdgeS003G001082F02AtanShifted.lo = N3.frac (958867970169629366747386216155813151930845676820910820087215602570647902030832286558723495931363194870906547637146544188908146122477761431098781228072009139507) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73d18d6a93beabbd : q11EdgeS003G001082F02AtanShifted.hi = N3.frac (958867970189717825332807230006070838889234130156391489761240889549205052422866389434080169960727106273817189850528921084169756444719304154634529025366657137357) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F02AtanShifted_exact : atanS q11EdgeS003G001082F02AtanReduced = q11EdgeS003G001082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G001082F02AtanReduced q11EdgeS003G001082F02AtanRatio q11EdgeS003G001082F02AtanIndex q11EdgeS003G001082F02AtanSeries q11EdgeS003G001082F02AtanShifted
    q11EdgeS003G001082F02AtanIndex_exact q11EdgeS003G001082F02AtanRatio_exact q11EdgeS003G001082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F02AtanSeries.lo = N3.frac (958867970169629366747386216155813151930845676820910820087215602570647902030832286558723495931363194870906547637146544188908146122477761431098781228072009139507) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acdb724ded4e8570
  have hBridge5 : q11EdgeS003G001082F02AtanSeries.hi = N3.frac (958867970189717825332807230006070838889234130156391489761240889549205052422866389434080169960727106273817189850528921084169756444719304154634529025366657137357) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9bbae5305509ac6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (958867970169629366747386216155813151930845676820910820087215602570647902030832286558723495931363194870906547637146544188908146122477761431098781228072009139507 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (958867970169629366747386216155813151930845676820910820087215602570647902030832286558723495931363194870906547637146544188908146122477761431098781228072009139507 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G001082F02AtanSeries.lo) = N3.frac (958867970169629366747386216155813151930845676820910820087215602570647902030832286558723495931363194870906547637146544188908146122477761431098781228072009139507) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (958867970189717825332807230006070838889234130156391489761240889549205052422866389434080169960727106273817189850528921084169756444719304154634529025366657137357 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (958867970189717825332807230006070838889234130156391489761240889549205052422866389434080169960727106273817189850528921084169756444719304154634529025366657137357 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G001082F02AtanSeries.hi) = N3.frac (958867970189717825332807230006070838889234130156391489761240889549205052422866389434080169960727106273817189850528921084169756444719304154634529025366657137357) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G001082F02AtanShifted.lo = N3.frac (958867970169629366747386216155813151930845676820910820087215602570647902030832286558723495931363194870906547637146544188908146122477761431098781228072009139507) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef6ed4900e589400
  have hBridge17 : q11EdgeS003G001082F02AtanShifted.hi = N3.frac (958867970189717825332807230006070838889234130156391489761240889549205052422866389434080169960727106273817189850528921084169756444719304154634529025366657137357) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73d18d6a93beabbd
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (958867970169629366747386216155813151930845676820910820087215602570647902030832286558723495931363194870906547637146544188908146122477761431098781228072009139507 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (958867970169629366747386216155813151930845676820910820087215602570647902030832286558723495931363194870906547637146544188908146122477761431098781228072009139507 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G001082F02AtanSeries.lo) = q11EdgeS003G001082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (958867970189717825332807230006070838889234130156391489761240889549205052422866389434080169960727106273817189850528921084169756444719304154634529025366657137357 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (958867970189717825332807230006070838889234130156391489761240889549205052422866389434080169960727106273817189850528921084169756444719304154634529025366657137357 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G001082F02AtanSeries.hi) = q11EdgeS003G001082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G001082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_751d92ff3b675e19 : q11EdgeS003G001082F02AtanPositive.lo = N3.frac (643464558550409359281005055316607297220251166512407841805890508877580442929141759803822802713744248119921591802383274665979158682648809399341993999167618987874955945506906151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_28462d9d73069f7a : q11EdgeS003G001082F02AtanPositive.hi = N3.frac (643464558550792516223293615157908430771813662362793556967344658645830194519215679744294530084812701014922666029383006245730342473461339745777692466026293790753999232405200857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F02AtanPositive_exact : atanP q11EdgeS003G001082F02AtanMagnitude = q11EdgeS003G001082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G001082F02AtanMagnitude q11EdgeS003G001082F02AtanReduced q11EdgeS003G001082F02AtanShifted q11EdgeS003G001082F02AtanPositive
    q11EdgeS003G001082F02AtanReduced_exact q11EdgeS003G001082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F02AtanMagnitude = N3.frac (24634624904000474434661) (1070117377850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt7 : (1 : Int) * 1070117377850000000000 < (24634624904000474434661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23564507526150474434660 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G001082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G001082F02AtanShifted.lo = N3.frac (958867970169629366747386216155813151930845676820910820087215602570647902030832286558723495931363194870906547637146544188908146122477761431098781228072009139507) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef6ed4900e589400
  have hBridge24 : q11EdgeS003G001082F02AtanShifted.hi = N3.frac (958867970189717825332807230006070838889234130156391489761240889549205052422866389434080169960727106273817189850528921084169756444719304154634529025366657137357) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73d18d6a93beabbd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (958867970189717825332807230006070838889234130156391489761240889549205052422866389434080169960727106273817189850528921084169756444719304154634529025366657137357 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (643464558550409359281005055316607297220251166512407841805890508877580442929141759803822802713744248119921591802383274665979158682648809399341993999167618987874955945506906151 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082F02AtanShifted.hi) = N3.frac (643464558550409359281005055316607297220251166512407841805890508877580442929141759803822802713744248119921591802383274665979158682648809399341993999167618987874955945506906151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (958867970169629366747386216155813151930845676820910820087215602570647902030832286558723495931363194870906547637146544188908146122477761431098781228072009139507 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (643464558550792516223293615157908430771813662362793556967344658645830194519215679744294530084812701014922666029383006245730342473461339745777692466026293790753999232405200857 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082F02AtanShifted.lo) = N3.frac (643464558550792516223293615157908430771813662362793556967344658645830194519215679744294530084812701014922666029383006245730342473461339745777692466026293790753999232405200857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G001082F02AtanPositive.lo = N3.frac (643464558550409359281005055316607297220251166512407841805890508877580442929141759803822802713744248119921591802383274665979158682648809399341993999167618987874955945506906151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_751d92ff3b675e19
  have hBridge46 : q11EdgeS003G001082F02AtanPositive.hi = N3.frac (643464558550792516223293615157908430771813662362793556967344658645830194519215679744294530084812701014922666029383006245730342473461339745777692466026293790753999232405200857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28462d9d73069f7a
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (643464558550409359281005055316607297220251166512407841805890508877580442929141759803822802713744248119921591802383274665979158682648809399341993999167618987874955945506906151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (643464558550409359281005055316607297220251166512407841805890508877580442929141759803822802713744248119921591802383274665979158682648809399341993999167618987874955945506906151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082F02AtanShifted.hi) = q11EdgeS003G001082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (643464558550792516223293615157908430771813662362793556967344658645830194519215679744294530084812701014922666029383006245730342473461339745777692466026293790753999232405200857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (643464558550792516223293615157908430771813662362793556967344658645830194519215679744294530084812701014922666029383006245730342473461339745777692466026293790753999232405200857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082F02AtanShifted.lo) = q11EdgeS003G001082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G001082F02AtanValue_exact : atanI q11EdgeS003G001082F02AtanArgument = q11EdgeS003G001082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G001082F02AtanArgument q11EdgeS003G001082F02AtanMagnitude q11EdgeS003G001082F02AtanPositive q11EdgeS003G001082F02AtanValue
    q11EdgeS003G001082F02AtanMagnitude_exact q11EdgeS003G001082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F02AtanArgument = N3.frac (24634624904000474434661) (1070117377850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt7 : (0 : Int) * 1070117377850000000000 ≤ (24634624904000474434661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24634624904000474434661 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G001082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082F02AtanPositive.lo = N3.frac (643464558550409359281005055316607297220251166512407841805890508877580442929141759803822802713744248119921591802383274665979158682648809399341993999167618987874955945506906151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_751d92ff3b675e19
  have hBridge10 : q11EdgeS003G001082F02AtanPositive.hi = N3.frac (643464558550792516223293615157908430771813662362793556967344658645830194519215679744294530084812701014922666029383006245730342473461339745777692466026293790753999232405200857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28462d9d73069f7a
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1679376528341 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (643464558550409359281005055316607297220251166512407841805890508877580442929141759803822802713744248119921591802383274665979158682648809399341993999167618987874955945506906151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 370728362819985592900987799814713536727289329742456018361271042137173470444636014530182308891909547213989956262762237231552897124091006151415716559737119588587535535676850176 rfl
  have hInt13 : (643464558550409359281005055316607297220251166512407841805890508877580442929141759803822802713744248119921591802383274665979158682648809399341993999167618987874955945506906151 : Int) * 1099511627776 < ((1679376528341 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 50557008416247865769709714166998474162992501583286420045228556936798949152645600683294551990434317811329159984454743907333363793364443934547664941015571611412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS003G001082F02AtanPositive.lo) = N3.frac (1679376528341) 1099511627776 := root129_rdn_cert (1679376528341 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1679376528343 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (643464558550792516223293615157908430771813662362793556967344658645830194519215679744294530084812701014922666029383006245730342473461339745777692466026293790753999232405200857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 370728504893121456042083870905449366487850533045048442833148976373021048760528382386673258914176418785746637982841306991898151073547577076741456918757244003696921888300204031 rfl
  have hInt17 : (643464558550792516223293615157908430771813662362793556967344658645830194519215679744294530084812701014922666029383006245730342473461339745777692466026293790753999232405200857 : Int) * 1099511627776 ≤ (1679376528343 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 50556866343112002628613643076262644402431298280693995573350622700951370836753232826803601968167446239572478264375674146988109843907873009221924581995447196303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS003G001082F02AtanPositive.hi) = N3.frac (1679376528343) 1099511627776 := root129_rup_cert (1679376528343 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G001082F02AtanValue.lo = N3.frac (1679376528341) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G001082F02AtanValue.hi = N3.frac (1679376528343) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1679376528341 : Int) * 1099511627776 = (1679376528341 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G001082F02AtanPositive.lo) = q11EdgeS003G001082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1679376528343 : Int) * 1099511627776 = (1679376528343 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G001082F02AtanPositive.hi) = q11EdgeS003G001082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G001082F02 : EV := ⟨⟨((438558881719 : Rat) / 137438953472), ((3508471053895 : Rat) / 1099511627776)⟩, ⟨((1744881869807 : Rat) / 1099511627776), ((436220467459 : Rat) / 274877906944)⟩, ⟨((1679376528341 : Rat) / 1099511627776), ((1679376528343 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G001082F02AtU_exact : edge q11EdgeS003G001082F02U q11EdgeS003G001082Y = q11EdgeS003G001082F02 := by
  refine q11Edge082_exact q11EdgeS003G001082F02U q11EdgeS003G001082Y q11EdgeS003G001082F02LogArgument q11EdgeS003G001082F02AtanArgument q11EdgeS003G001082F02LogValue q11EdgeS003G001082F02AtanValue q11EdgeS003G001082F02
    q11EdgeS003G001082F02LogArgument_exact q11EdgeS003G001082F02AtanArgument_exact q11EdgeS003G001082F02LogValue_exact q11EdgeS003G001082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F02U = N3.frac (24634624904000474434661) (5043673888841805445000) := rfl
  have hBridge5 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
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
  have hInt17 : 0 < (5043673888841805445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5043673888841805444999 rfl
  have hInt18 : (0 : Int) * 5043673888841805445000 ≤ (24634624904000474434661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24634624904000474434661 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G001082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008734777768361089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008734777768361088 rfl
  have hInt22 : (0 : Int) * 1008734777768361089 ≤ (214023475570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214023475570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G001082F02LogValue.lo = N3.frac (1744881869807) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G001082F02LogValue.hi = N3.frac (436220467459) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1744881869807 : Int) * (1099511627776 : Int) = (1744881869807 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F02LogValue.lo) = N3.frac (1744881869807) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (436220467459 : Int) * (274877906944 : Int) = (436220467459 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F02LogValue.hi) = N3.frac (436220467459) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G001082F02AtanValue.lo = N3.frac (1679376528341) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G001082F02AtanValue.hi = N3.frac (1679376528343) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1744881869807 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (645370242031 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F02LogValue.lo) - (1 : Rat)) = N3.frac (645370242031) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5545578087491761588190650040320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24634624904000474434661 : Int) * (645370242031 : Int) * (5545578087491761588190650040320000 : Int) = (15898453836637686326035997465436491 : Int) * 5043673888841805445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F02LogValue.lo) - (1 : Rat))) = N3.frac (15898453836637686326035997465436491) (5545578087491761588190650040320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8664965761705877481547890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214023475570000000 : Int) * (1679376528341 : Int) * (8664965761705877481547890688 : Int) = (2808015635829854891635703125 : Int) * 1008734777768361089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G001082Y * q11EdgeS003G001082F02AtanValue.lo) = N3.frac (2808015635829854891635703125) (8664965761705877481547890688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5545578087491761588190650040320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8664965761705877481547890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5545578087491761588190650040320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15898453836637686326035997465436491 : Int) * 8664965761705877481547890688 + (2808015635829854891635703125 : Int) * 5545578087491761588190650040320000) * (5545578087491761588190650040320000 : Int) = (17695583843568793456682847465436491 : Int) * 5545578087491761588190650040320000 * 8664965761705877481547890688 := rfl
  have hBridge57 : ((q11EdgeS003G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082F02AtanValue.lo)) = N3.frac (17695583843568793456682847465436491) (5545578087491761588190650040320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((436220467459 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (161342560515 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F02LogValue.hi) - (1 : Rat)) = N3.frac (161342560515) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5231677441029963762444009472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24634624904000474434661 : Int) * (161342560515 : Int) * (5231677441029963762444009472000 : Int) = (14998541355992538158728312475511 : Int) * 5043673888841805445000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F02LogValue.hi) - (1 : Rat))) = N3.frac (14998541355992538158728312475511) (5231677441029963762444009472000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8664965761705877481547890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214023475570000000 : Int) * (1679376528343 : Int) * (8664965761705877481547890688 : Int) = (2808015635833199008441484375 : Int) * 1008734777768361089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G001082Y * q11EdgeS003G001082F02AtanValue.hi) = N3.frac (2808015635833199008441484375) (8664965761705877481547890688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5231677441029963762444009472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8664965761705877481547890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (277278904374588079409532502016000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((14998541355992538158728312475511 : Int) * 8664965761705877481547890688 + (2808015635833199008441484375 : Int) * 5231677441029963762444009472000) * (277278904374588079409532502016000 : Int) = (884779192214266890682728061202083 : Int) * 5231677441029963762444009472000 * 8664965761705877481547890688 := rfl
  have hBridge77 : ((q11EdgeS003G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082F02AtanValue.hi)) = N3.frac (884779192214266890682728061202083) (277278904374588079409532502016000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5545578087491761588190650040320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3508471053752 : Int) * 5545578087491761588190650040320000 ≤ (17695583843568793456682847465436491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2789012655688336065420430478934016 rfl
  have hInt80 : (17695583843568793456682847465436491 : Int) * 1099511627776 < ((3508471053752 : Int)+1) * 5545578087491761588190650040320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756565431803425522770219561385983 rfl
  have hBridge81 : (rdn ((q11EdgeS003G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082F02AtanValue.lo))) = N3.frac (3508471053752) 1099511627776 := root129_rdn_cert (3508471053752 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (277278904374588079409532502016000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3508471053895 : Int)-1) * 277278904374588079409532502016000 < (884779192214266890682728061202083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158288826976719962732630961553407 rfl
  have hInt84 : (884779192214266890682728061202083 : Int) * 1099511627776 ≤ (3508471053895 : Int) * 277278904374588079409532502016000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118990077397868116676901540462592 rfl
  have hBridge85 : (rup ((q11EdgeS003G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082F02AtanValue.hi))) = N3.frac (3508471053895) 1099511627776 := root129_rup_cert (3508471053895 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G001082F02.g.lo = N3.frac (438558881719) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3508471053752 : Int) * 137438953472 = (438558881719 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082F02AtanValue.lo))) = q11EdgeS003G001082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G001082F02.g.hi = N3.frac (3508471053895) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3508471053895 : Int) * 1099511627776 = (3508471053895 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082F02AtanValue.hi))) = q11EdgeS003G001082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G001082F02.l.lo = N3.frac (1744881869807) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1744881869807 : Int) * 1099511627776 = (1744881869807 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F02LogValue.lo) = q11EdgeS003G001082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G001082F02.l.hi = N3.frac (436220467459) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (436220467459 : Int) * 274877906944 = (436220467459 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F02LogValue.hi) = q11EdgeS003G001082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G001082F02.a.lo = N3.frac (1679376528341) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1679376528341 : Int) * 1099511627776 = (1679376528341 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G001082F02AtanValue.lo = q11EdgeS003G001082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G001082F02.a.hi = N3.frac (1679376528343) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1679376528343 : Int) * 1099511627776 = (1679376528343 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G001082F02AtanValue.hi = q11EdgeS003G001082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G001082F02_exact : edge (q11EdgeS003G001082X + frequencyEdge 2) q11EdgeS003G001082Y = q11EdgeS003G001082F02 := by
  rw [q11EdgeS003G001082F02U_exact]
  exact q11EdgeS003G001082F02AtU_exact

end Li2Lean.P0.Q11Data
end
