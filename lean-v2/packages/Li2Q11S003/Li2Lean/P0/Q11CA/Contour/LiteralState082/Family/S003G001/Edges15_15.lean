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
def q11EdgeS003G001082E2U : Rat := ((1938092404212349932161 : Rat) / 5043673888841805445000)
def q11EdgeS003G001082E2LogArgument : Rat := ((4901353369642166467689891303776781302129921 : Rat) / 25438646296984620828154076727231648025000000)
def q11EdgeS003G001082E2AtanArgument : Rat := ((1938092404212349932161 : Rat) / 1070117377850000000000)
theorem q11EdgeS003G001082E2U_exact : q11EdgeS003G001082X - 2 = q11EdgeS003G001082E2U := by
  have hBridge1 : q11EdgeS003G001082X = N3.frac (12025440181895960822161) (5043673888841805445000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025440181895960822161 : Int) * 1 - (2 : Int) * 5043673888841805445000) * (5043673888841805445000 : Int) = (1938092404212349932161 : Int) * 5043673888841805445000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G001082X - (2 : Rat)) = N3.frac (1938092404212349932161) (5043673888841805445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G001082E2U = N3.frac (1938092404212349932161) (5043673888841805445000) := rfl
  have hInt9 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1938092404212349932161 : Int) * 5043673888841805445000 = (1938092404212349932161 : Int) * 5043673888841805445000 := rfl
  have hBridge12 : (q11EdgeS003G001082X - (2 : Rat)) = q11EdgeS003G001082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G001082E2LogArgument_exact : q11EdgeS003G001082E2U ^ 2 + q11EdgeS003G001082Y ^ 2 = q11EdgeS003G001082E2LogArgument := by
  have hBridge1 : q11EdgeS003G001082E2U = N3.frac (1938092404212349932161) (5043673888841805445000) := rfl
  have hInt2 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1938092404212349932161 : Int) * (1938092404212349932161 : Int) * (25438646296984620828154076727231648025000000 : Int) = (3756202167265606797067391303776781302129921 : Int) * 5043673888841805445000 * 5043673888841805445000 := rfl
  have hBridge6 : (q11EdgeS003G001082E2U * q11EdgeS003G001082E2U) = N3.frac (3756202167265606797067391303776781302129921) (25438646296984620828154076727231648025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082E2U ^ 2) = (q11EdgeS003G001082E2U * q11EdgeS003G001082E2U) := pow_two q11EdgeS003G001082E2U
  have hBridge8 : (q11EdgeS003G001082E2U ^ 2) = N3.frac (3756202167265606797067391303776781302129921) (25438646296984620828154076727231648025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3756202167265606797067391303776781302129921 : Int) * 1017545851879384833126163069089265921 + (45806048095062386824900000000000000 : Int) * 25438646296984620828154076727231648025000000) * (25438646296984620828154076727231648025000000 : Int) = (4901353369642166467689891303776781302129921 : Int) * 25438646296984620828154076727231648025000000 * 1017545851879384833126163069089265921 := rfl
  have hBridge21 : ((q11EdgeS003G001082E2U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = N3.frac (4901353369642166467689891303776781302129921) (25438646296984620828154076727231648025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G001082E2LogArgument = N3.frac (4901353369642166467689891303776781302129921) (25438646296984620828154076727231648025000000) := rfl
  have hInt23 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4901353369642166467689891303776781302129921 : Int) * 25438646296984620828154076727231648025000000 = (4901353369642166467689891303776781302129921 : Int) * 25438646296984620828154076727231648025000000 := rfl
  have hBridge26 : ((q11EdgeS003G001082E2U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = q11EdgeS003G001082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G001082E2AtanArgument_exact : q11EdgeS003G001082E2U / q11EdgeS003G001082Y = q11EdgeS003G001082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G001082E2U = N3.frac (1938092404212349932161) (5043673888841805445000) := rfl
  have hBridge2 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214023475570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1938092404212349932161 : Int) * 1008734777768361089 * (1070117377850000000000 : Int) = (1938092404212349932161 : Int) * 5043673888841805445000 * (214023475570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G001082E2U / q11EdgeS003G001082Y) = N3.frac (1938092404212349932161) (1070117377850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G001082E2AtanArgument = N3.frac (1938092404212349932161) (1070117377850000000000) := rfl
  have hInt10 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1938092404212349932161 : Int) * 1070117377850000000000 = (1938092404212349932161 : Int) * 1070117377850000000000 := rfl
  have hBridge13 : (q11EdgeS003G001082E2U / q11EdgeS003G001082Y) = q11EdgeS003G001082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G001082E2LogK : Int := -2
def q11EdgeS003G001082E2LogDown : Rat := ((211846768843 : Rat) / 274877906944)
def q11EdgeS003G001082E2LogUp : Rat := ((847387075373 : Rat) / 1099511627776)
def q11EdgeS003G001082E2LogY : Rat := ((-63031138101 : Rat) / 486724675787)
theorem q11EdgeS003G001082E2LogK_exact : logRed q11EdgeS003G001082E2LogArgument = q11EdgeS003G001082E2LogK := by
  have hBridge1 : q11EdgeS003G001082E2LogArgument = N3.frac (4901353369642166467689891303776781302129921) (25438646296984620828154076727231648025000000) := rfl
  have hInt2 : (25438646296984620828154076727231648025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8529601530332581286444071734445847471651519 : Int) * 4901353369642166467689891303776781302129921 + (1643428298594494649910635849887427128936247 : Int) * 25438646296984620828154076727231648025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G001082E2LogArgument.num = (4901353369642166467689891303776781302129921 : Int) ∧ q11EdgeS003G001082E2LogArgument.den = (25438646296984620828154076727231648025000000 : Nat) := N3.canonical hInt2 (-8529601530332581286444071734445847471651519) (1643428298594494649910635849887427128936247) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4901353369642166467689891303776781302129921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4901353369642166467689891303776781302129921 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4901353369642166467689891303776781302129921 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25438646296984620828154076727231648025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25438646296984620828154076727231648025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25438646296984620828154076727231648025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3179830787123077603519259590903956003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4901353369642166467689891303776781302129921 : Int) * 8 * (3179830787123077603519259590903956003125000 : Int) = (4901353369642166467689891303776781302129921 : Int) * 25438646296984620828154076727231648025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G001082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4901353369642166467689891303776781302129921) (3179830787123077603519259590903956003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (3179830787123077603519259590903956003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3179830787123077603519259590903956003124999 rfl
  have hInt42 : (4 : Int) * 3179830787123077603519259590903956003125000 < (4901353369642166467689891303776781302129921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1984736960434188988992635547714519893889762 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G001082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS003G001082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G001082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4901353369642166467689891303776781302129921 : Int) - (Nat.log2 25438646296984620828154076727231648025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS003G001082E2LogArgument (-3) he hBridge43
theorem q11EdgeS003G001082E2LogDown_exact : rdn (q11EdgeS003G001082E2LogArgument / pow2z q11EdgeS003G001082E2LogK) = q11EdgeS003G001082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G001082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G001082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G001082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G001082E2LogArgument = N3.frac (4901353369642166467689891303776781302129921) (25438646296984620828154076727231648025000000) := rfl
  have hInt11 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6359661574246155207038519181807912006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4901353369642166467689891303776781302129921 : Int) * 4 * (6359661574246155207038519181807912006250000 : Int) = (4901353369642166467689891303776781302129921 : Int) * 25438646296984620828154076727231648025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G001082E2LogArgument / pow2z q11EdgeS003G001082E2LogK) = N3.frac (4901353369642166467689891303776781302129921) (6359661574246155207038519181807912006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6359661574246155207038519181807912006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (847387075372 : Int) * 6359661574246155207038519181807912006250000 ≤ (4901353369642166467689891303776781302129921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4502179028916578974186803592717809469285696 rfl
  have hInt19 : (4901353369642166467689891303776781302129921 : Int) * 1099511627776 < ((847387075372 : Int)+1) * 6359661574246155207038519181807912006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1857482545329576232851715589090102536964303 rfl
  have hBridge20 : (rdn (q11EdgeS003G001082E2LogArgument / pow2z q11EdgeS003G001082E2LogK)) = N3.frac (847387075372) 1099511627776 := root129_rdn_cert (847387075372 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G001082E2LogDown = N3.frac (211846768843) (274877906944) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (847387075372 : Int) * 274877906944 = (211846768843 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G001082E2LogArgument / pow2z q11EdgeS003G001082E2LogK)) = q11EdgeS003G001082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G001082E2LogUp_exact : rup (q11EdgeS003G001082E2LogArgument / pow2z q11EdgeS003G001082E2LogK) = q11EdgeS003G001082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS003G001082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G001082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G001082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G001082E2LogArgument = N3.frac (4901353369642166467689891303776781302129921) (25438646296984620828154076727231648025000000) := rfl
  have hInt18 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6359661574246155207038519181807912006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4901353369642166467689891303776781302129921 : Int) * 4 * (6359661574246155207038519181807912006250000 : Int) = (4901353369642166467689891303776781302129921 : Int) * 25438646296984620828154076727231648025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G001082E2LogArgument / pow2z q11EdgeS003G001082E2LogK) = N3.frac (4901353369642166467689891303776781302129921) (6359661574246155207038519181807912006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6359661574246155207038519181807912006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((847387075373 : Int)-1) * 6359661574246155207038519181807912006250000 < (4901353369642166467689891303776781302129921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4502179028916578974186803592717809469285695 rfl
  have hInt26 : (4901353369642166467689891303776781302129921 : Int) * 1099511627776 ≤ (847387075373 : Int) * 6359661574246155207038519181807912006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1857482545329576232851715589090102536964304 rfl
  have hBridge27 : (rup (q11EdgeS003G001082E2LogArgument / pow2z q11EdgeS003G001082E2LogK)) = N3.frac (847387075373) 1099511627776 := root129_rup_cert (847387075373 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G001082E2LogUp = N3.frac (847387075373) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (847387075373 : Int) * 1099511627776 = (847387075373 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G001082E2LogArgument / pow2z q11EdgeS003G001082E2LogK)) = q11EdgeS003G001082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G001082E2LogY_exact : logCoordinate q11EdgeS003G001082E2LogDown = q11EdgeS003G001082E2LogY := by
  have hBridge1 : q11EdgeS003G001082E2LogDown = N3.frac (211846768843) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((211846768843 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-63031138101 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G001082E2LogDown - (1 : Rat)) = N3.frac (-63031138101) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((211846768843 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (486724675787 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G001082E2LogDown + (1 : Rat)) = N3.frac (486724675787) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-63031138101 : Int) * 274877906944 * (486724675787 : Int) = (-63031138101 : Int) * 274877906944 * (486724675787 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G001082E2LogDown - (1 : Rat)) / (q11EdgeS003G001082E2LogDown + (1 : Rat))) = N3.frac (-63031138101) (486724675787) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G001082E2LogDown = ((q11EdgeS003G001082E2LogDown - (1 : Rat)) / (q11EdgeS003G001082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G001082E2LogDown = N3.frac (-63031138101) (486724675787) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G001082E2LogY = N3.frac (-63031138101) (486724675787) := rfl
  have hInt23 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-63031138101 : Int) * 486724675787 = (-63031138101 : Int) * 486724675787 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G001082E2LogDown = q11EdgeS003G001082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G001082E2LogH0 : Rat := ((41270708632549051258658150372105483692562606266414261328048771925216880540884132955196596237805593703091536021842969204 : Rat) / 41038958872142826567396557611954878236557638208383119577071442975768201391755503038174921502484156486858323362205681695)
def q11EdgeS003G001082E2LogH1 : Rat := ((174996857834696614019228625791703841649025665216518852322327222997460736475510557722772355315127 : Rat) / 519697778307627331659068101084593879559972308051543216100860404838862284276727155828363865816965)
def q11EdgeS003G001082E2LogH2 : Rat := ((148024049880669726642930845923227378500032854099531586346082228636101024 : Rat) / 731244944371945503982942164984850536922950394140837777330010314601372495)
def q11EdgeS003G001082E2LogH3 : Rat := ((89357905705278365730706541326117919708929074305 : Rat) / 617342452851138403885606556526288374228084639771)
def q11EdgeS003G001082E2LogH4 : Rat := ((2641666329552328909738868 : Rat) / 23453190091976066142867531)
def q11EdgeS003G001082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082E2LogP1 : Rat := ((3972924370307333886201 : Rat) / 236900910019960264069369)
def q11EdgeS003G001082E2LogP2 : Rat := ((15784128052181925472523973354347409218212401 : Rat) / 56122041168285309444146050593298943111644058161)
def q11EdgeS003G001082E2LogP3 : Rat := ((62709147002565200797885550821639213508528058682401638425580978601 : Rat) / 13295362624944463708780766636088191580417279893469777769636551174570409)
def q11EdgeS003G001082E2LogP4 : Rat := ((249138698367676384612511103007264026973304195260812663759031776437624859654669950184801 : Rat) / 3149683504894711100964049097482387148848317018494201309702184271750680510768043368656750701921)
def q11EdgeS003G001082E2LogP5 : Rat := ((989809206331589493072935086478436134599061048117095603864115634931929538705491901187718827128679969453831001 : Rat) / 746162888584415028498119229308270513391957058334238537764935326832149116213736418875907663681530117942878606585557849)
def q11EdgeS003G001082E2LogP6 : Rat := ((3932437117789332107844824846433761108298033602013465885135082420159697645859581520296184145820703291329531695049866222984819917201 : Rat) / 176766667328770140363788462384230224581077463448908609358084015650033415079441690865855913991936816980784661719665703944722009313545698427281)
theorem q11EdgeS003G001082E2LogH6_exact : hsum (q11EdgeS003G001082E2LogY ^ 2) 6 0 = q11EdgeS003G001082E2LogH6 := by
  have hBridge1 : q11EdgeS003G001082E2LogY = N3.frac (-63031138101) (486724675787) := rfl
  have hInt2 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63031138101 : Int) * (-63031138101 : Int) * (236900910019960264069369 : Int) = (3972924370307333886201 : Int) * 486724675787 * 486724675787 := rfl
  have hBridge6 : (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogY) = N3.frac (3972924370307333886201) (236900910019960264069369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082E2LogY ^ 2) = (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogY) := pow_two q11EdgeS003G001082E2LogY
  have hBridge8 : (q11EdgeS003G001082E2LogY ^ 2) = N3.frac (3972924370307333886201) (236900910019960264069369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G001082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G001082E2LogH5_exact : hsum (q11EdgeS003G001082E2LogY ^ 2) 5 1 = q11EdgeS003G001082E2LogH5 := by
  have hBridge1 : q11EdgeS003G001082E2LogY = N3.frac (-63031138101) (486724675787) := rfl
  have hInt2 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63031138101 : Int) * (-63031138101 : Int) * (236900910019960264069369 : Int) = (3972924370307333886201 : Int) * 486724675787 * 486724675787 := rfl
  have hBridge6 : (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogY) = N3.frac (3972924370307333886201) (236900910019960264069369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082E2LogY ^ 2) = (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogY) := pow_two q11EdgeS003G001082E2LogY
  have hBridge8 : (q11EdgeS003G001082E2LogY ^ 2) = N3.frac (3972924370307333886201) (236900910019960264069369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3972924370307333886201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 236900910019960264069369 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G001082E2LogY ^ 2) * q11EdgeS003G001082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082E2LogY ^ 2) * q11EdgeS003G001082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082E2LogY ^ 2) * q11EdgeS003G001082E2LogH6)) = q11EdgeS003G001082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082E2LogY ^ 2) 5 0 q11EdgeS003G001082E2LogH6 q11EdgeS003G001082E2LogH5 q11EdgeS003G001082E2LogH6_exact hBridge32
theorem q11EdgeS003G001082E2LogH4_exact : hsum (q11EdgeS003G001082E2LogY ^ 2) 4 2 = q11EdgeS003G001082E2LogH4 := by
  have hBridge1 : q11EdgeS003G001082E2LogY = N3.frac (-63031138101) (486724675787) := rfl
  have hInt2 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63031138101 : Int) * (-63031138101 : Int) * (236900910019960264069369 : Int) = (3972924370307333886201 : Int) * 486724675787 * 486724675787 := rfl
  have hBridge6 : (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogY) = N3.frac (3972924370307333886201) (236900910019960264069369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082E2LogY ^ 2) = (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogY) := pow_two q11EdgeS003G001082E2LogY
  have hBridge8 : (q11EdgeS003G001082E2LogY ^ 2) = N3.frac (3972924370307333886201) (236900910019960264069369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082E2LogH4 = N3.frac (2641666329552328909738868) (23453190091976066142867531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2605910010219562904763059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3972924370307333886201 : Int) * (1 : Int) * (2605910010219562904763059 : Int) = (3972924370307333886201 : Int) * 236900910019960264069369 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G001082E2LogY ^ 2) * q11EdgeS003G001082E2LogH5) = N3.frac (3972924370307333886201) (2605910010219562904763059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2605910010219562904763059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23453190091976066142867531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2605910010219562904763059 + (3972924370307333886201 : Int) * 9) * (23453190091976066142867531 : Int) = (2641666329552328909738868 : Int) * 9 * 2605910010219562904763059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082E2LogY ^ 2) * q11EdgeS003G001082E2LogH5)) = N3.frac (2641666329552328909738868) (23453190091976066142867531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23453190091976066142867531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23453190091976066142867531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2641666329552328909738868 : Int) * 23453190091976066142867531 = (2641666329552328909738868 : Int) * 23453190091976066142867531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082E2LogY ^ 2) * q11EdgeS003G001082E2LogH5)) = q11EdgeS003G001082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082E2LogY ^ 2) 4 1 q11EdgeS003G001082E2LogH5 q11EdgeS003G001082E2LogH4 q11EdgeS003G001082E2LogH5_exact hBridge32
theorem q11EdgeS003G001082E2LogH3_exact : hsum (q11EdgeS003G001082E2LogY ^ 2) 3 3 = q11EdgeS003G001082E2LogH3 := by
  have hBridge1 : q11EdgeS003G001082E2LogY = N3.frac (-63031138101) (486724675787) := rfl
  have hInt2 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63031138101 : Int) * (-63031138101 : Int) * (236900910019960264069369 : Int) = (3972924370307333886201 : Int) * 486724675787 * 486724675787 := rfl
  have hBridge6 : (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogY) = N3.frac (3972924370307333886201) (236900910019960264069369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082E2LogY ^ 2) = (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogY) := pow_two q11EdgeS003G001082E2LogY
  have hBridge8 : (q11EdgeS003G001082E2LogY ^ 2) = N3.frac (3972924370307333886201) (236900910019960264069369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082E2LogH3 = N3.frac (89357905705278365730706541326117919708929074305) (617342452851138403885606556526288374228084639771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082E2LogH4 = N3.frac (2641666329552328909738868) (23453190091976066142867531) := rfl
  have hInt19 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23453190091976066142867531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (617342452851138403885606556526288374228084639771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3972924370307333886201 : Int) * (2641666329552328909738868 : Int) * (617342452851138403885606556526288374228084639771 : Int) = (1166126726544308032762747536648151962059840052 : Int) * 236900910019960264069369 * 23453190091976066142867531 := rfl
  have hBridge23 : ((q11EdgeS003G001082E2LogY ^ 2) * q11EdgeS003G001082E2LogH4) = N3.frac (1166126726544308032762747536648151962059840052) (617342452851138403885606556526288374228084639771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (617342452851138403885606556526288374228084639771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (617342452851138403885606556526288374228084639771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 617342452851138403885606556526288374228084639771 + (1166126726544308032762747536648151962059840052 : Int) * 7) * (617342452851138403885606556526288374228084639771 : Int) = (89357905705278365730706541326117919708929074305 : Int) * 7 * 617342452851138403885606556526288374228084639771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082E2LogY ^ 2) * q11EdgeS003G001082E2LogH4)) = N3.frac (89357905705278365730706541326117919708929074305) (617342452851138403885606556526288374228084639771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (617342452851138403885606556526288374228084639771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (617342452851138403885606556526288374228084639771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (89357905705278365730706541326117919708929074305 : Int) * 617342452851138403885606556526288374228084639771 = (89357905705278365730706541326117919708929074305 : Int) * 617342452851138403885606556526288374228084639771 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082E2LogY ^ 2) * q11EdgeS003G001082E2LogH4)) = q11EdgeS003G001082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082E2LogY ^ 2) 3 2 q11EdgeS003G001082E2LogH4 q11EdgeS003G001082E2LogH3 q11EdgeS003G001082E2LogH4_exact hBridge32
theorem q11EdgeS003G001082E2LogH2_exact : hsum (q11EdgeS003G001082E2LogY ^ 2) 2 4 = q11EdgeS003G001082E2LogH2 := by
  have hBridge1 : q11EdgeS003G001082E2LogY = N3.frac (-63031138101) (486724675787) := rfl
  have hInt2 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63031138101 : Int) * (-63031138101 : Int) * (236900910019960264069369 : Int) = (3972924370307333886201 : Int) * 486724675787 * 486724675787 := rfl
  have hBridge6 : (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogY) = N3.frac (3972924370307333886201) (236900910019960264069369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082E2LogY ^ 2) = (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogY) := pow_two q11EdgeS003G001082E2LogY
  have hBridge8 : (q11EdgeS003G001082E2LogY ^ 2) = N3.frac (3972924370307333886201) (236900910019960264069369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082E2LogH2 = N3.frac (148024049880669726642930845923227378500032854099531586346082228636101024) (731244944371945503982942164984850536922950394140837777330010314601372495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082E2LogH3 = N3.frac (89357905705278365730706541326117919708929074305) (617342452851138403885606556526288374228084639771) := rfl
  have hInt19 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (617342452851138403885606556526288374228084639771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (146248988874389100796588432996970107384590078828167555466002062920274499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3972924370307333886201 : Int) * (89357905705278365730706541326117919708929074305 : Int) * (146248988874389100796588432996970107384590078828167555466002062920274499 : Int) = (355012201256125169268482585251454223088555054272806176016033143165305 : Int) * 236900910019960264069369 * 617342452851138403885606556526288374228084639771 := rfl
  have hBridge23 : ((q11EdgeS003G001082E2LogY ^ 2) * q11EdgeS003G001082E2LogH3) = N3.frac (355012201256125169268482585251454223088555054272806176016033143165305) (146248988874389100796588432996970107384590078828167555466002062920274499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (146248988874389100796588432996970107384590078828167555466002062920274499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (731244944371945503982942164984850536922950394140837777330010314601372495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 146248988874389100796588432996970107384590078828167555466002062920274499 + (355012201256125169268482585251454223088555054272806176016033143165305 : Int) * 5) * (731244944371945503982942164984850536922950394140837777330010314601372495 : Int) = (148024049880669726642930845923227378500032854099531586346082228636101024 : Int) * 5 * 146248988874389100796588432996970107384590078828167555466002062920274499 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082E2LogY ^ 2) * q11EdgeS003G001082E2LogH3)) = N3.frac (148024049880669726642930845923227378500032854099531586346082228636101024) (731244944371945503982942164984850536922950394140837777330010314601372495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (731244944371945503982942164984850536922950394140837777330010314601372495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (731244944371945503982942164984850536922950394140837777330010314601372495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (148024049880669726642930845923227378500032854099531586346082228636101024 : Int) * 731244944371945503982942164984850536922950394140837777330010314601372495 = (148024049880669726642930845923227378500032854099531586346082228636101024 : Int) * 731244944371945503982942164984850536922950394140837777330010314601372495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082E2LogY ^ 2) * q11EdgeS003G001082E2LogH3)) = q11EdgeS003G001082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082E2LogY ^ 2) 2 3 q11EdgeS003G001082E2LogH3 q11EdgeS003G001082E2LogH2 q11EdgeS003G001082E2LogH3_exact hBridge32
theorem q11EdgeS003G001082E2LogH1_exact : hsum (q11EdgeS003G001082E2LogY ^ 2) 1 5 = q11EdgeS003G001082E2LogH1 := by
  have hBridge1 : q11EdgeS003G001082E2LogY = N3.frac (-63031138101) (486724675787) := rfl
  have hInt2 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63031138101 : Int) * (-63031138101 : Int) * (236900910019960264069369 : Int) = (3972924370307333886201 : Int) * 486724675787 * 486724675787 := rfl
  have hBridge6 : (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogY) = N3.frac (3972924370307333886201) (236900910019960264069369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082E2LogY ^ 2) = (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogY) := pow_two q11EdgeS003G001082E2LogY
  have hBridge8 : (q11EdgeS003G001082E2LogY ^ 2) = N3.frac (3972924370307333886201) (236900910019960264069369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082E2LogH1 = N3.frac (174996857834696614019228625791703841649025665216518852322327222997460736475510557722772355315127) (519697778307627331659068101084593879559972308051543216100860404838862284276727155828363865816965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082E2LogH2 = N3.frac (148024049880669726642930845923227378500032854099531586346082228636101024) (731244944371945503982942164984850536922950394140837777330010314601372495) := rfl
  have hInt19 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (731244944371945503982942164984850536922950394140837777330010314601372495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (173232592769209110553022700361531293186657436017181072033620134946287428092242385276121288605655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3972924370307333886201 : Int) * (148024049880669726642930845923227378500032854099531586346082228636101024 : Int) * (173232592769209110553022700361531293186657436017181072033620134946287428092242385276121288605655 : Int) = (588088355162501155401975143390849487456076399779260096235696017057769461089390815550355569824 : Int) * 236900910019960264069369 * 731244944371945503982942164984850536922950394140837777330010314601372495 := rfl
  have hBridge23 : ((q11EdgeS003G001082E2LogY ^ 2) * q11EdgeS003G001082E2LogH2) = N3.frac (588088355162501155401975143390849487456076399779260096235696017057769461089390815550355569824) (173232592769209110553022700361531293186657436017181072033620134946287428092242385276121288605655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (173232592769209110553022700361531293186657436017181072033620134946287428092242385276121288605655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (519697778307627331659068101084593879559972308051543216100860404838862284276727155828363865816965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 173232592769209110553022700361531293186657436017181072033620134946287428092242385276121288605655 + (588088355162501155401975143390849487456076399779260096235696017057769461089390815550355569824 : Int) * 3) * (519697778307627331659068101084593879559972308051543216100860404838862284276727155828363865816965 : Int) = (174996857834696614019228625791703841649025665216518852322327222997460736475510557722772355315127 : Int) * 3 * 173232592769209110553022700361531293186657436017181072033620134946287428092242385276121288605655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082E2LogY ^ 2) * q11EdgeS003G001082E2LogH2)) = N3.frac (174996857834696614019228625791703841649025665216518852322327222997460736475510557722772355315127) (519697778307627331659068101084593879559972308051543216100860404838862284276727155828363865816965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (519697778307627331659068101084593879559972308051543216100860404838862284276727155828363865816965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (519697778307627331659068101084593879559972308051543216100860404838862284276727155828363865816965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (174996857834696614019228625791703841649025665216518852322327222997460736475510557722772355315127 : Int) * 519697778307627331659068101084593879559972308051543216100860404838862284276727155828363865816965 = (174996857834696614019228625791703841649025665216518852322327222997460736475510557722772355315127 : Int) * 519697778307627331659068101084593879559972308051543216100860404838862284276727155828363865816965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082E2LogY ^ 2) * q11EdgeS003G001082E2LogH2)) = q11EdgeS003G001082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082E2LogY ^ 2) 1 4 q11EdgeS003G001082E2LogH2 q11EdgeS003G001082E2LogH1 q11EdgeS003G001082E2LogH2_exact hBridge32
theorem q11EdgeS003G001082E2LogH0_exact : hsum (q11EdgeS003G001082E2LogY ^ 2) 0 6 = q11EdgeS003G001082E2LogH0 := by
  have hBridge1 : q11EdgeS003G001082E2LogY = N3.frac (-63031138101) (486724675787) := rfl
  have hInt2 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63031138101 : Int) * (-63031138101 : Int) * (236900910019960264069369 : Int) = (3972924370307333886201 : Int) * 486724675787 * 486724675787 := rfl
  have hBridge6 : (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogY) = N3.frac (3972924370307333886201) (236900910019960264069369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082E2LogY ^ 2) = (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogY) := pow_two q11EdgeS003G001082E2LogY
  have hBridge8 : (q11EdgeS003G001082E2LogY ^ 2) = N3.frac (3972924370307333886201) (236900910019960264069369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082E2LogH0 = N3.frac (41270708632549051258658150372105483692562606266414261328048771925216880540884132955196596237805593703091536021842969204) (41038958872142826567396557611954878236557638208383119577071442975768201391755503038174921502484156486858323362205681695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082E2LogH1 = N3.frac (174996857834696614019228625791703841649025665216518852322327222997460736475510557722772355315127) (519697778307627331659068101084593879559972308051543216100860404838862284276727155828363865816965) := rfl
  have hInt19 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (519697778307627331659068101084593879559972308051543216100860404838862284276727155828363865816965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41038958872142826567396557611954878236557638208383119577071442975768201391755503038174921502484156486858323362205681695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3972924370307333886201 : Int) * (174996857834696614019228625791703841649025665216518852322327222997460736475510557722772355315127 : Int) * (41038958872142826567396557611954878236557638208383119577071442975768201391755503038174921502484156486858323362205681695 : Int) = (231749760406224691261592760150605456004968058031141750977328949448679149128629917021674735321437216233212659637287509 : Int) * 236900910019960264069369 * 519697778307627331659068101084593879559972308051543216100860404838862284276727155828363865816965 := rfl
  have hBridge23 : ((q11EdgeS003G001082E2LogY ^ 2) * q11EdgeS003G001082E2LogH1) = N3.frac (231749760406224691261592760150605456004968058031141750977328949448679149128629917021674735321437216233212659637287509) (41038958872142826567396557611954878236557638208383119577071442975768201391755503038174921502484156486858323362205681695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41038958872142826567396557611954878236557638208383119577071442975768201391755503038174921502484156486858323362205681695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41038958872142826567396557611954878236557638208383119577071442975768201391755503038174921502484156486858323362205681695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41038958872142826567396557611954878236557638208383119577071442975768201391755503038174921502484156486858323362205681695 + (231749760406224691261592760150605456004968058031141750977328949448679149128629917021674735321437216233212659637287509 : Int) * 1) * (41038958872142826567396557611954878236557638208383119577071442975768201391755503038174921502484156486858323362205681695 : Int) = (41270708632549051258658150372105483692562606266414261328048771925216880540884132955196596237805593703091536021842969204 : Int) * 1 * 41038958872142826567396557611954878236557638208383119577071442975768201391755503038174921502484156486858323362205681695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082E2LogY ^ 2) * q11EdgeS003G001082E2LogH1)) = N3.frac (41270708632549051258658150372105483692562606266414261328048771925216880540884132955196596237805593703091536021842969204) (41038958872142826567396557611954878236557638208383119577071442975768201391755503038174921502484156486858323362205681695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41038958872142826567396557611954878236557638208383119577071442975768201391755503038174921502484156486858323362205681695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41038958872142826567396557611954878236557638208383119577071442975768201391755503038174921502484156486858323362205681695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41270708632549051258658150372105483692562606266414261328048771925216880540884132955196596237805593703091536021842969204 : Int) * 41038958872142826567396557611954878236557638208383119577071442975768201391755503038174921502484156486858323362205681695 = (41270708632549051258658150372105483692562606266414261328048771925216880540884132955196596237805593703091536021842969204 : Int) * 41038958872142826567396557611954878236557638208383119577071442975768201391755503038174921502484156486858323362205681695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082E2LogY ^ 2) * q11EdgeS003G001082E2LogH1)) = q11EdgeS003G001082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082E2LogY ^ 2) 0 5 q11EdgeS003G001082E2LogH1 q11EdgeS003G001082E2LogH0 q11EdgeS003G001082E2LogH1_exact hBridge32
theorem q11EdgeS003G001082E2LogP0_exact : (q11EdgeS003G001082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G001082E2LogP0 := by
  have hBridge1 : q11EdgeS003G001082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G001082E2LogP1_exact : (q11EdgeS003G001082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G001082E2LogP1 := by
  have hBridge1 : q11EdgeS003G001082E2LogP1 = N3.frac (3972924370307333886201) (236900910019960264069369) := rfl
  have hBridge2 : q11EdgeS003G001082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082E2LogY = N3.frac (-63031138101) (486724675787) := rfl
  have hInt4 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63031138101 : Int) * (-63031138101 : Int) * (236900910019960264069369 : Int) = (3972924370307333886201 : Int) * 486724675787 * 486724675787 := rfl
  have hBridge8 : (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogY) = N3.frac (3972924370307333886201) (236900910019960264069369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082E2LogY ^ 2) = (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogY) := pow_two q11EdgeS003G001082E2LogY
  have hBridge10 : (q11EdgeS003G001082E2LogY ^ 2) = N3.frac (3972924370307333886201) (236900910019960264069369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3972924370307333886201 : Int) * (236900910019960264069369 : Int) = (3972924370307333886201 : Int) * 1 * 236900910019960264069369 := rfl
  have hBridge15 : (q11EdgeS003G001082E2LogP0 * (q11EdgeS003G001082E2LogY ^ 2)) = N3.frac (3972924370307333886201) (236900910019960264069369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3972924370307333886201 : Int) * 236900910019960264069369 = (3972924370307333886201 : Int) * 236900910019960264069369 := rfl
  have hBridge19 : (q11EdgeS003G001082E2LogP0 * (q11EdgeS003G001082E2LogY ^ 2)) = q11EdgeS003G001082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082E2LogY ^ 2) 0 q11EdgeS003G001082E2LogP0 q11EdgeS003G001082E2LogP1 q11EdgeS003G001082E2LogP0_exact hBridge19
theorem q11EdgeS003G001082E2LogP2_exact : (q11EdgeS003G001082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G001082E2LogP2 := by
  have hBridge1 : q11EdgeS003G001082E2LogP2 = N3.frac (15784128052181925472523973354347409218212401) (56122041168285309444146050593298943111644058161) := rfl
  have hBridge2 : q11EdgeS003G001082E2LogP1 = N3.frac (3972924370307333886201) (236900910019960264069369) := rfl
  have hBridge3 : q11EdgeS003G001082E2LogY = N3.frac (-63031138101) (486724675787) := rfl
  have hInt4 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63031138101 : Int) * (-63031138101 : Int) * (236900910019960264069369 : Int) = (3972924370307333886201 : Int) * 486724675787 * 486724675787 := rfl
  have hBridge8 : (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogY) = N3.frac (3972924370307333886201) (236900910019960264069369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082E2LogY ^ 2) = (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogY) := pow_two q11EdgeS003G001082E2LogY
  have hBridge10 : (q11EdgeS003G001082E2LogY ^ 2) = N3.frac (3972924370307333886201) (236900910019960264069369) := hBridge9.trans hBridge8
  have hInt11 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56122041168285309444146050593298943111644058161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3972924370307333886201 : Int) * (3972924370307333886201 : Int) * (56122041168285309444146050593298943111644058161 : Int) = (15784128052181925472523973354347409218212401 : Int) * 236900910019960264069369 * 236900910019960264069369 := rfl
  have hBridge15 : (q11EdgeS003G001082E2LogP1 * (q11EdgeS003G001082E2LogY ^ 2)) = N3.frac (15784128052181925472523973354347409218212401) (56122041168285309444146050593298943111644058161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56122041168285309444146050593298943111644058161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (56122041168285309444146050593298943111644058161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15784128052181925472523973354347409218212401 : Int) * 56122041168285309444146050593298943111644058161 = (15784128052181925472523973354347409218212401 : Int) * 56122041168285309444146050593298943111644058161 := rfl
  have hBridge19 : (q11EdgeS003G001082E2LogP1 * (q11EdgeS003G001082E2LogY ^ 2)) = q11EdgeS003G001082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082E2LogY ^ 2) 1 q11EdgeS003G001082E2LogP1 q11EdgeS003G001082E2LogP2 q11EdgeS003G001082E2LogP1_exact hBridge19
theorem q11EdgeS003G001082E2LogP3_exact : (q11EdgeS003G001082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G001082E2LogP3 := by
  have hBridge1 : q11EdgeS003G001082E2LogP3 = N3.frac (62709147002565200797885550821639213508528058682401638425580978601) (13295362624944463708780766636088191580417279893469777769636551174570409) := rfl
  have hBridge2 : q11EdgeS003G001082E2LogP2 = N3.frac (15784128052181925472523973354347409218212401) (56122041168285309444146050593298943111644058161) := rfl
  have hBridge3 : q11EdgeS003G001082E2LogY = N3.frac (-63031138101) (486724675787) := rfl
  have hInt4 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63031138101 : Int) * (-63031138101 : Int) * (236900910019960264069369 : Int) = (3972924370307333886201 : Int) * 486724675787 * 486724675787 := rfl
  have hBridge8 : (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogY) = N3.frac (3972924370307333886201) (236900910019960264069369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082E2LogY ^ 2) = (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogY) := pow_two q11EdgeS003G001082E2LogY
  have hBridge10 : (q11EdgeS003G001082E2LogY ^ 2) = N3.frac (3972924370307333886201) (236900910019960264069369) := hBridge9.trans hBridge8
  have hInt11 : (56122041168285309444146050593298943111644058161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13295362624944463708780766636088191580417279893469777769636551174570409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15784128052181925472523973354347409218212401 : Int) * (3972924370307333886201 : Int) * (13295362624944463708780766636088191580417279893469777769636551174570409 : Int) = (62709147002565200797885550821639213508528058682401638425580978601 : Int) * 56122041168285309444146050593298943111644058161 * 236900910019960264069369 := rfl
  have hBridge15 : (q11EdgeS003G001082E2LogP2 * (q11EdgeS003G001082E2LogY ^ 2)) = N3.frac (62709147002565200797885550821639213508528058682401638425580978601) (13295362624944463708780766636088191580417279893469777769636551174570409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13295362624944463708780766636088191580417279893469777769636551174570409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13295362624944463708780766636088191580417279893469777769636551174570409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62709147002565200797885550821639213508528058682401638425580978601 : Int) * 13295362624944463708780766636088191580417279893469777769636551174570409 = (62709147002565200797885550821639213508528058682401638425580978601 : Int) * 13295362624944463708780766636088191580417279893469777769636551174570409 := rfl
  have hBridge19 : (q11EdgeS003G001082E2LogP2 * (q11EdgeS003G001082E2LogY ^ 2)) = q11EdgeS003G001082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082E2LogY ^ 2) 2 q11EdgeS003G001082E2LogP2 q11EdgeS003G001082E2LogP3 q11EdgeS003G001082E2LogP2_exact hBridge19
theorem q11EdgeS003G001082E2LogP4_exact : (q11EdgeS003G001082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G001082E2LogP4 := by
  have hBridge1 : q11EdgeS003G001082E2LogP4 = N3.frac (249138698367676384612511103007264026973304195260812663759031776437624859654669950184801) (3149683504894711100964049097482387148848317018494201309702184271750680510768043368656750701921) := rfl
  have hBridge2 : q11EdgeS003G001082E2LogP3 = N3.frac (62709147002565200797885550821639213508528058682401638425580978601) (13295362624944463708780766636088191580417279893469777769636551174570409) := rfl
  have hBridge3 : q11EdgeS003G001082E2LogY = N3.frac (-63031138101) (486724675787) := rfl
  have hInt4 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63031138101 : Int) * (-63031138101 : Int) * (236900910019960264069369 : Int) = (3972924370307333886201 : Int) * 486724675787 * 486724675787 := rfl
  have hBridge8 : (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogY) = N3.frac (3972924370307333886201) (236900910019960264069369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082E2LogY ^ 2) = (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogY) := pow_two q11EdgeS003G001082E2LogY
  have hBridge10 : (q11EdgeS003G001082E2LogY ^ 2) = N3.frac (3972924370307333886201) (236900910019960264069369) := hBridge9.trans hBridge8
  have hInt11 : (13295362624944463708780766636088191580417279893469777769636551174570409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3149683504894711100964049097482387148848317018494201309702184271750680510768043368656750701921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62709147002565200797885550821639213508528058682401638425580978601 : Int) * (3972924370307333886201 : Int) * (3149683504894711100964049097482387148848317018494201309702184271750680510768043368656750701921 : Int) = (249138698367676384612511103007264026973304195260812663759031776437624859654669950184801 : Int) * 13295362624944463708780766636088191580417279893469777769636551174570409 * 236900910019960264069369 := rfl
  have hBridge15 : (q11EdgeS003G001082E2LogP3 * (q11EdgeS003G001082E2LogY ^ 2)) = N3.frac (249138698367676384612511103007264026973304195260812663759031776437624859654669950184801) (3149683504894711100964049097482387148848317018494201309702184271750680510768043368656750701921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3149683504894711100964049097482387148848317018494201309702184271750680510768043368656750701921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3149683504894711100964049097482387148848317018494201309702184271750680510768043368656750701921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (249138698367676384612511103007264026973304195260812663759031776437624859654669950184801 : Int) * 3149683504894711100964049097482387148848317018494201309702184271750680510768043368656750701921 = (249138698367676384612511103007264026973304195260812663759031776437624859654669950184801 : Int) * 3149683504894711100964049097482387148848317018494201309702184271750680510768043368656750701921 := rfl
  have hBridge19 : (q11EdgeS003G001082E2LogP3 * (q11EdgeS003G001082E2LogY ^ 2)) = q11EdgeS003G001082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082E2LogY ^ 2) 3 q11EdgeS003G001082E2LogP3 q11EdgeS003G001082E2LogP4 q11EdgeS003G001082E2LogP3_exact hBridge19
theorem q11EdgeS003G001082E2LogP5_exact : (q11EdgeS003G001082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G001082E2LogP5 := by
  have hBridge1 : q11EdgeS003G001082E2LogP5 = N3.frac (989809206331589493072935086478436134599061048117095603864115634931929538705491901187718827128679969453831001) (746162888584415028498119229308270513391957058334238537764935326832149116213736418875907663681530117942878606585557849) := rfl
  have hBridge2 : q11EdgeS003G001082E2LogP4 = N3.frac (249138698367676384612511103007264026973304195260812663759031776437624859654669950184801) (3149683504894711100964049097482387148848317018494201309702184271750680510768043368656750701921) := rfl
  have hBridge3 : q11EdgeS003G001082E2LogY = N3.frac (-63031138101) (486724675787) := rfl
  have hInt4 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63031138101 : Int) * (-63031138101 : Int) * (236900910019960264069369 : Int) = (3972924370307333886201 : Int) * 486724675787 * 486724675787 := rfl
  have hBridge8 : (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogY) = N3.frac (3972924370307333886201) (236900910019960264069369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082E2LogY ^ 2) = (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogY) := pow_two q11EdgeS003G001082E2LogY
  have hBridge10 : (q11EdgeS003G001082E2LogY ^ 2) = N3.frac (3972924370307333886201) (236900910019960264069369) := hBridge9.trans hBridge8
  have hInt11 : (3149683504894711100964049097482387148848317018494201309702184271750680510768043368656750701921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (746162888584415028498119229308270513391957058334238537764935326832149116213736418875907663681530117942878606585557849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (249138698367676384612511103007264026973304195260812663759031776437624859654669950184801 : Int) * (3972924370307333886201 : Int) * (746162888584415028498119229308270513391957058334238537764935326832149116213736418875907663681530117942878606585557849 : Int) = (989809206331589493072935086478436134599061048117095603864115634931929538705491901187718827128679969453831001 : Int) * 3149683504894711100964049097482387148848317018494201309702184271750680510768043368656750701921 * 236900910019960264069369 := rfl
  have hBridge15 : (q11EdgeS003G001082E2LogP4 * (q11EdgeS003G001082E2LogY ^ 2)) = N3.frac (989809206331589493072935086478436134599061048117095603864115634931929538705491901187718827128679969453831001) (746162888584415028498119229308270513391957058334238537764935326832149116213736418875907663681530117942878606585557849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (746162888584415028498119229308270513391957058334238537764935326832149116213736418875907663681530117942878606585557849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (746162888584415028498119229308270513391957058334238537764935326832149116213736418875907663681530117942878606585557849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (989809206331589493072935086478436134599061048117095603864115634931929538705491901187718827128679969453831001 : Int) * 746162888584415028498119229308270513391957058334238537764935326832149116213736418875907663681530117942878606585557849 = (989809206331589493072935086478436134599061048117095603864115634931929538705491901187718827128679969453831001 : Int) * 746162888584415028498119229308270513391957058334238537764935326832149116213736418875907663681530117942878606585557849 := rfl
  have hBridge19 : (q11EdgeS003G001082E2LogP4 * (q11EdgeS003G001082E2LogY ^ 2)) = q11EdgeS003G001082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082E2LogY ^ 2) 4 q11EdgeS003G001082E2LogP4 q11EdgeS003G001082E2LogP5 q11EdgeS003G001082E2LogP4_exact hBridge19
theorem q11EdgeS003G001082E2LogP6_exact : (q11EdgeS003G001082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G001082E2LogP6 := by
  have hBridge1 : q11EdgeS003G001082E2LogP6 = N3.frac (3932437117789332107844824846433761108298033602013465885135082420159697645859581520296184145820703291329531695049866222984819917201) (176766667328770140363788462384230224581077463448908609358084015650033415079441690865855913991936816980784661719665703944722009313545698427281) := rfl
  have hBridge2 : q11EdgeS003G001082E2LogP5 = N3.frac (989809206331589493072935086478436134599061048117095603864115634931929538705491901187718827128679969453831001) (746162888584415028498119229308270513391957058334238537764935326832149116213736418875907663681530117942878606585557849) := rfl
  have hBridge3 : q11EdgeS003G001082E2LogY = N3.frac (-63031138101) (486724675787) := rfl
  have hInt4 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63031138101 : Int) * (-63031138101 : Int) * (236900910019960264069369 : Int) = (3972924370307333886201 : Int) * 486724675787 * 486724675787 := rfl
  have hBridge8 : (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogY) = N3.frac (3972924370307333886201) (236900910019960264069369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082E2LogY ^ 2) = (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogY) := pow_two q11EdgeS003G001082E2LogY
  have hBridge10 : (q11EdgeS003G001082E2LogY ^ 2) = N3.frac (3972924370307333886201) (236900910019960264069369) := hBridge9.trans hBridge8
  have hInt11 : (746162888584415028498119229308270513391957058334238537764935326832149116213736418875907663681530117942878606585557849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (176766667328770140363788462384230224581077463448908609358084015650033415079441690865855913991936816980784661719665703944722009313545698427281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (989809206331589493072935086478436134599061048117095603864115634931929538705491901187718827128679969453831001 : Int) * (3972924370307333886201 : Int) * (176766667328770140363788462384230224581077463448908609358084015650033415079441690865855913991936816980784661719665703944722009313545698427281 : Int) = (3932437117789332107844824846433761108298033602013465885135082420159697645859581520296184145820703291329531695049866222984819917201 : Int) * 746162888584415028498119229308270513391957058334238537764935326832149116213736418875907663681530117942878606585557849 * 236900910019960264069369 := rfl
  have hBridge15 : (q11EdgeS003G001082E2LogP5 * (q11EdgeS003G001082E2LogY ^ 2)) = N3.frac (3932437117789332107844824846433761108298033602013465885135082420159697645859581520296184145820703291329531695049866222984819917201) (176766667328770140363788462384230224581077463448908609358084015650033415079441690865855913991936816980784661719665703944722009313545698427281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (176766667328770140363788462384230224581077463448908609358084015650033415079441690865855913991936816980784661719665703944722009313545698427281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (176766667328770140363788462384230224581077463448908609358084015650033415079441690865855913991936816980784661719665703944722009313545698427281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3932437117789332107844824846433761108298033602013465885135082420159697645859581520296184145820703291329531695049866222984819917201 : Int) * 176766667328770140363788462384230224581077463448908609358084015650033415079441690865855913991936816980784661719665703944722009313545698427281 = (3932437117789332107844824846433761108298033602013465885135082420159697645859581520296184145820703291329531695049866222984819917201 : Int) * 176766667328770140363788462384230224581077463448908609358084015650033415079441690865855913991936816980784661719665703944722009313545698427281 := rfl
  have hBridge19 : (q11EdgeS003G001082E2LogP5 * (q11EdgeS003G001082E2LogY ^ 2)) = q11EdgeS003G001082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082E2LogY ^ 2) 5 q11EdgeS003G001082E2LogP5 q11EdgeS003G001082E2LogP6 q11EdgeS003G001082E2LogP5_exact hBridge19
def q11EdgeS003G001082E2LogPositive : QI := ⟨((-905314872857 : Rat) / 549755813888), ((-1810629745699 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G001082E2LogPositive_exact : logPos q11EdgeS003G001082E2LogArgument q11EdgeS003G001082E2LogK = q11EdgeS003G001082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G001082E2LogArgument q11EdgeS003G001082E2LogK q11EdgeS003G001082E2LogDown q11EdgeS003G001082E2LogUp q11EdgeS003G001082E2LogY q11EdgeS003G001082E2LogH0 q11EdgeS003G001082E2LogP6 q11EdgeS003G001082E2LogPositive
    q11EdgeS003G001082E2LogDown_exact q11EdgeS003G001082E2LogUp_exact q11EdgeS003G001082E2LogY_exact q11EdgeS003G001082E2LogH0_exact q11EdgeS003G001082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082E2LogDown = N3.frac (211846768843) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G001082E2LogUp = N3.frac (847387075373) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G001082E2LogY = N3.frac (-63031138101) (486724675787) := rfl
  have hBridge7 : q11EdgeS003G001082E2LogH0 = N3.frac (41270708632549051258658150372105483692562606266414261328048771925216880540884132955196596237805593703091536021842969204) (41038958872142826567396557611954878236557638208383119577071442975768201391755503038174921502484156486858323362205681695) := rfl
  have hBridge8 : q11EdgeS003G001082E2LogP6 = N3.frac (3932437117789332107844824846433761108298033602013465885135082420159697645859581520296184145820703291329531695049866222984819917201) (176766667328770140363788462384230224581077463448908609358084015650033415079441690865855913991936816980784661719665703944722009313545698427281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (211846768843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211846768842 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G001082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (486724675787 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 486724675786 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-63031138101 : Int) * 1 < (0 : Int) * 486724675787 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63031138100 rfl
  have hBridge16 : q11EdgeS003G001082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G001082E2LogY) = N3.frac (63031138101) (486724675787) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-63031138101) (486724675787))
  have hInt18 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (41038958872142826567396557611954878236557638208383119577071442975768201391755503038174921502484156486858323362205681695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19974673951679744446973859608338605064961578747913717421633750641317036319666319391028782152490775981170290364671968192208195618965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-63031138101 : Int) * (41270708632549051258658150372105483692562606266414261328048771925216880540884132955196596237805593703091536021842969204 : Int) * (19974673951679744446973859608338605064961578747913717421633750641317036319666319391028782152490775981170290364671968192208195618965 : Int) = (-2601339735344332113541009748053405280765317062166845303844145808081796841748887360938641903070261413889858597637000344433214041604 : Int) * 486724675787 * 41038958872142826567396557611954878236557638208383119577071442975768201391755503038174921502484156486858323362205681695 := rfl
  have hBridge22 : (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogH0) = N3.frac (-2601339735344332113541009748053405280765317062166845303844145808081796841748887360938641903070261413889858597637000344433214041604) (19974673951679744446973859608338605064961578747913717421633750641317036319666319391028782152490775981170290364671968192208195618965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19974673951679744446973859608338605064961578747913717421633750641317036319666319391028782152490775981170290364671968192208195618965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19974673951679744446973859608338605064961578747913717421633750641317036319666319391028782152490775981170290364671968192208195618965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2601339735344332113541009748053405280765317062166845303844145808081796841748887360938641903070261413889858597637000344433214041604 : Int) * (19974673951679744446973859608338605064961578747913717421633750641317036319666319391028782152490775981170290364671968192208195618965 : Int) = (-5202679470688664227082019496106810561530634124333690607688291616163593683497774721877283806140522827779717195274000688866428083208 : Int) * 1 * 19974673951679744446973859608338605064961578747913717421633750641317036319666319391028782152490775981170290364671968192208195618965 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogH0)) = N3.frac (-5202679470688664227082019496106810561530634124333690607688291616163593683497774721877283806140522827779717195274000688866428083208) (19974673951679744446973859608338605064961578747913717421633750641317036319666319391028782152490775981170290364671968192208195618965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (176766667328770140363788462384230224581077463448908609358084015650033415079441690865855913991936816980784661719665703944722009313545698427281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86036698845544131906011421589015701080791126292302385728806476704769548010257653835654799045982004177161170684366759634517946952978724494426820520945147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63031138101 : Int) * (3932437117789332107844824846433761108298033602013465885135082420159697645859581520296184145820703291329531695049866222984819917201 : Int) * (86036698845544131906011421589015701080791126292302385728806476704769548010257653835654799045982004177161170684366759634517946952978724494426820520945147 : Int) = (247865987044877795914120580373722513765976173035249239867601583065103208790579873659856317318551471140736948170344735982531444627711616375301 : Int) * 486724675787 * 176766667328770140363788462384230224581077463448908609358084015650033415079441690865855913991936816980784661719665703944722009313545698427281 := rfl
  have hBridge32 : ((-q11EdgeS003G001082E2LogY) * q11EdgeS003G001082E2LogP6) = N3.frac (247865987044877795914120580373722513765976173035249239867601583065103208790579873659856317318551471140736948170344735982531444627711616375301) (86036698845544131906011421589015701080791126292302385728806476704769548010257653835654799045982004177161170684366759634517946952978724494426820520945147) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (486724675787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-63031138101 : Int) * (-63031138101 : Int) * (236900910019960264069369 : Int) = (3972924370307333886201 : Int) * 486724675787 * 486724675787 := rfl
  have hBridge37 : (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogY) = N3.frac (3972924370307333886201) (236900910019960264069369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G001082E2LogY ^ 2) = (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogY) := pow_two q11EdgeS003G001082E2LogY
  have hBridge39 : (q11EdgeS003G001082E2LogY ^ 2) = N3.frac (3972924370307333886201) (236900910019960264069369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 236900910019960264069369 - (3972924370307333886201 : Int) * 1) * (236900910019960264069369 : Int) = (232927985649652930183168 : Int) * 1 * 236900910019960264069369 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G001082E2LogY ^ 2)) = N3.frac (232927985649652930183168) (236900910019960264069369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (86036698845544131906011421589015701080791126292302385728806476704769548010257653835654799045982004177161170684366759634517946952978724494426820520945147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (236900910019960264069369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (84593828501333740027467380840950426078571450354102922480496460202340114542154439810457476856035338368976237453750748295892001390226141076893938046992384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (232927985649652930183168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (247865987044877795914120580373722513765976173035249239867601583065103208790579873659856317318551471140736948170344735982531444627711616375301 : Int) * 236900910019960264069369 * (84593828501333740027467380840950426078571450354102922480496460202340114542154439810457476856035338368976237453750748295892001390226141076893938046992384 : Int) = (247865987044877795914120580373722513765976173035249239867601583065103208790579873659856317318551471140736948170344735982531444627711616375301 : Int) * 86036698845544131906011421589015701080791126292302385728806476704769548010257653835654799045982004177161170684366759634517946952978724494426820520945147 * (232927985649652930183168 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G001082E2LogY) * q11EdgeS003G001082E2LogP6) / ((1 : Rat) - (q11EdgeS003G001082E2LogY ^ 2))) = N3.frac (247865987044877795914120580373722513765976173035249239867601583065103208790579873659856317318551471140736948170344735982531444627711616375301) (84593828501333740027467380840950426078571450354102922480496460202340114542154439810457476856035338368976237453750748295892001390226141076893938046992384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (84593828501333740027467380840950426078571450354102922480496460202340114542154439810457476856035338368976237453750748295892001390226141076893938046992384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (42296914250666870013733690420475213039285725177051461240248230101170057271077219905228738428017669184488118726875374147946000695113070538446969023496192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (247865987044877795914120580373722513765976173035249239867601583065103208790579873659856317318551471140736948170344735982531444627711616375301 : Int) * (42296914250666870013733690420475213039285725177051461240248230101170057271077219905228738428017669184488118726875374147946000695113070538446969023496192 : Int) = (247865987044877795914120580373722513765976173035249239867601583065103208790579873659856317318551471140736948170344735982531444627711616375301 : Int) * 1 * 84593828501333740027467380840950426078571450354102922480496460202340114542154439810457476856035338368976237453750748295892001390226141076893938046992384 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G001082E2LogY) * q11EdgeS003G001082E2LogP6) / ((1 : Rat) - (q11EdgeS003G001082E2LogY ^ 2)))) = N3.frac (247865987044877795914120580373722513765976173035249239867601583065103208790579873659856317318551471140736948170344735982531444627711616375301) (42296914250666870013733690420475213039285725177051461240248230101170057271077219905228738428017669184488118726875374147946000695113070538446969023496192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS003G001082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G001082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS003G001082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS003G001082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((847387075373 : Int) * 274877906944 - (211846768843 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G001082E2LogUp - q11EdgeS003G001082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (847387075372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (211846768843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (847387075372 : Int) = (1 : Int) * 1099511627776 * (211846768843 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G001082E2LogUp - q11EdgeS003G001082E2LogDown) / q11EdgeS003G001082E2LogDown) = N3.frac (1) (847387075372) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (19974673951679744446973859608338605064961578747913717421633750641317036319666319391028782152490775981170290364671968192208195618965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (42296914250666870013733690420475213039285725177051461240248230101170057271077219905228738428017669184488118726875374147946000695113070538446969023496192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2326330283786677850755352973126136717160714884737830368213652655564353149909247094787580613540971805146846529978145578137030038231218879614583296292290560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5202679470688664227082019496106810561530634124333690607688291616163593683497774721877283806140522827779717195274000688866428083208 : Int) * 42296914250666870013733690420475213039285725177051461240248230101170057271077219905228738428017669184488118726875374147946000695113070538446969023496192 - (247865987044877795914120580373722513765976173035249239867601583065103208790579873659856317318551471140736948170344735982531444627711616375301 : Int) * 19974673951679744446973859608338605064961578747913717421633750641317036319666319391028782152490775981170290364671968192208195618965) * (2326330283786677850755352973126136717160714884737830368213652655564353149909247094787580613540971805146846529978145578137030038231218879614583296292290560 : Int) = (-605924824557789171133719007353274278912115510091878710230973141457474048778594382740525022353229864691916589496315761722449444047585887928847588193163027 : Int) * 19974673951679744446973859608338605064961578747913717421633750641317036319666319391028782152490775981170290364671968192208195618965 * 42296914250666870013733690420475213039285725177051461240248230101170057271077219905228738428017669184488118726875374147946000695113070538446969023496192 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082E2LogY) * q11EdgeS003G001082E2LogP6) / ((1 : Rat) - (q11EdgeS003G001082E2LogY ^ 2))))) = N3.frac (-605924824557789171133719007353274278912115510091878710230973141457474048778594382740525022353229864691916589496315761722449444047585887928847588193163027) (2326330283786677850755352973126136717160714884737830368213652655564353149909247094787580613540971805146846529978145578137030038231218879614583296292290560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G001082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2326330283786677850755352973126136717160714884737830368213652655564353149909247094787580613540971805146846529978145578137030038231218879614583296292290560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (221856144312541756701979920685399696079322327111990963765492692524371447554516515234716473917100124849972393987478788198187831709977996789415673856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-605924824557789171133719007353274278912115510091878710230973141457474048778594382740525022353229864691916589496315761722449444047585887928847588193163027 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 2326330283786677850755352973126136717160714884737830368213652655564353149909247094787580613540971805146846529978145578137030038231218879614583296292290560) * (221856144312541756701979920685399696079322327111990963765492692524371447554516515234716473917100124849972393987478788198187831709977996789415673856000000000000000000000 : Int) = (-365343416125649984350164101553178393327214383510497810502957187227644029030793795582279780499545813594021261396152483965291802430504279917330153993560468164852487523491 : Int) * 2326330283786677850755352973126136717160714884737830368213652655564353149909247094787580613540971805146846529978145578137030038231218879614583296292290560 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082E2LogY) * q11EdgeS003G001082E2LogP6) / ((1 : Rat) - (q11EdgeS003G001082E2LogY ^ 2))))) + ((q11EdgeS003G001082E2LogK : Rat) * L2.hi)) = N3.frac (-365343416125649984350164101553178393327214383510497810502957187227644029030793795582279780499545813594021261396152483965291802430504279917330153993560468164852487523491) (221856144312541756701979920685399696079322327111990963765492692524371447554516515234716473917100124849972393987478788198187831709977996789415673856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (19974673951679744446973859608338605064961578747913717421633750641317036319666319391028782152490775981170290364671968192208195618965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (42296914250666870013733690420475213039285725177051461240248230101170057271077219905228738428017669184488118726875374147946000695113070538446969023496192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2326330283786677850755352973126136717160714884737830368213652655564353149909247094787580613540971805146846529978145578137030038231218879614583296292290560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5202679470688664227082019496106810561530634124333690607688291616163593683497774721877283806140522827779717195274000688866428083208 : Int) * 42296914250666870013733690420475213039285725177051461240248230101170057271077219905228738428017669184488118726875374147946000695113070538446969023496192 + (247865987044877795914120580373722513765976173035249239867601583065103208790579873659856317318551471140736948170344735982531444627711616375301 : Int) * 19974673951679744446973859608338605064961578747913717421633750641317036319666319391028782152490775981170290364671968192208195618965) * (2326330283786677850755352973126136717160714884737830368213652655564353149909247094787580613540971805146846529978145578137030038231218879614583296292290560 : Int) = (-605924824530523912558782449802721015071006033577621331197095725072037874641433029773561236250645669786875927670834697423711523089507429019799310391879917 : Int) * 19974673951679744446973859608338605064961578747913717421633750641317036319666319391028782152490775981170290364671968192208195618965 * 42296914250666870013733690420475213039285725177051461240248230101170057271077219905228738428017669184488118726875374147946000695113070538446969023496192 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082E2LogY) * q11EdgeS003G001082E2LogP6) / ((1 : Rat) - (q11EdgeS003G001082E2LogY ^ 2))))) = N3.frac (-605924824530523912558782449802721015071006033577621331197095725072037874641433029773561236250645669786875927670834697423711523089507429019799310391879917) (2326330283786677850755352973126136717160714884737830368213652655564353149909247094787580613540971805146846529978145578137030038231218879614583296292290560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2326330283786677850755352973126136717160714884737830368213652655564353149909247094787580613540971805146846529978145578137030038231218879614583296292290560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (847387075372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2326330283786677850755352973126136717160714884737830368213652655564353149909247094787580613540971805146846529978145578137030038231218879614583296292290560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-605924824530523912558782449802721015071006033577621331197095725072037874641433029773561236250645669786875927670834697423711523089507429019799310391879917 : Int) * 847387075372 + (1 : Int) * 2326330283786677850755352973126136717160714884737830368213652655564353149909247094787580613540971805146846529978145578137030038231218879614583296292290560) * (2326330283786677850755352973126136717160714884737830368213652655564353149909247094787580613540971805146846529978145578137030038231218879614583296292290560 : Int) = (-605924824527778614274919167029428524409095323892876693238093547646255397780816207458021682861296573622406923901849458738172642540595862869187305516083437 : Int) * 2326330283786677850755352973126136717160714884737830368213652655564353149909247094787580613540971805146846529978145578137030038231218879614583296292290560 * 847387075372 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082E2LogY) * q11EdgeS003G001082E2LogP6) / ((1 : Rat) - (q11EdgeS003G001082E2LogY ^ 2))))) + ((q11EdgeS003G001082E2LogUp - q11EdgeS003G001082E2LogDown) / q11EdgeS003G001082E2LogDown)) = N3.frac (-605924824527778614274919167029428524409095323892876693238093547646255397780816207458021682861296573622406923901849458738172642540595862869187305516083437) (2326330283786677850755352973126136717160714884737830368213652655564353149909247094787580613540971805146846529978145578137030038231218879614583296292290560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G001082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2326330283786677850755352973126136717160714884737830368213652655564353149909247094787580613540971805146846529978145578137030038231218879614583296292290560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (221856144312541756701979920685399696079322327111990963765492692524371447554516515234716473917100124849972393987478788198187831709977996789415673856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-605924824527778614274919167029428524409095323892876693238093547646255397780816207458021682861296573622406923901849458738172642540595862869187305516083437 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 2326330283786677850755352973126136717160714884737830368213652655564353149909247094787580613540971805146846529978145578137030038231218879614583296292290560) * (221856144312541756701979920685399696079322327111990963765492692524371447554516515234716473917100124849972393987478788198187831709977996789415673856000000000000000000000 : Int) = (-365343416122787954619991705761989284459137020291689227202633603283257135593007170617219351327816555508857684619500315062458770340608429142952870634648760500436253832029 : Int) * 2326330283786677850755352973126136717160714884737830368213652655564353149909247094787580613540971805146846529978145578137030038231218879614583296292290560 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082E2LogY) * q11EdgeS003G001082E2LogP6) / ((1 : Rat) - (q11EdgeS003G001082E2LogY ^ 2))))) + ((q11EdgeS003G001082E2LogUp - q11EdgeS003G001082E2LogDown) / q11EdgeS003G001082E2LogDown)) + ((q11EdgeS003G001082E2LogK : Rat) * L2.lo)) = N3.frac (-365343416122787954619991705761989284459137020291689227202633603283257135593007170617219351327816555508857684619500315062458770340608429142952870634648760500436253832029) (221856144312541756701979920685399696079322327111990963765492692524371447554516515234716473917100124849972393987478788198187831709977996789415673856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (221856144312541756701979920685399696079322327111990963765492692524371447554516515234716473917100124849972393987478788198187831709977996789415673856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1810629745714 : Int) * 221856144312541756701979920685399696079322327111990963765492692524371447554516515234716473917100124849972393987478788198187831709977996789415673856000000000000000000000 ≤ (-365343416125649984350164101553178393327214383510497810502957187227644029030793795582279780499545813594021261396152483965291802430504279917330153993560468164852487523491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148026639434902199483395230838404498879145912789375603022579808181239321574256995298112639934582186232132747069969187453732194916385631066820479362413932123679551913984 rfl
  have hInt115 : (-365343416125649984350164101553178393327214383510497810502957187227644029030793795582279780499545813594021261396152483965291802430504279917330153993560468164852487523491 : Int) * 1099511627776 < ((-1810629745714 : Int)+1) * 221856144312541756701979920685399696079322327111990963765492692524371447554516515234716473917100124849972393987478788198187831709977996789415673856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73829504877639557218584689846995197200176414322615360742912884343132125980259519936603833982517938617839646917509600744455636793592365722595194493586067876320448086015 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082E2LogY) * q11EdgeS003G001082E2LogP6) / ((1 : Rat) - (q11EdgeS003G001082E2LogY ^ 2))))) + ((q11EdgeS003G001082E2LogK : Rat) * L2.hi))) = N3.frac (-1810629745714) 1099511627776 := root129_rdn_cert (-1810629745714 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (221856144312541756701979920685399696079322327111990963765492692524371447554516515234716473917100124849972393987478788198187831709977996789415673856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1810629745699 : Int)-1) * 221856144312541756701979920685399696079322327111990963765492692524371447554516515234716473917100124849972393987478788198187831709977996789415673856000000000000000000000 < (-365343416122787954619991705761989284459137020291689227202633603283257135593007170617219351327816555508857684619500315062458770340608429142952870634648760500436253832029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188875586424474563127744831425427229978849617120776160520693974940663657705857386825274003078193575255696653360101243782132598220650614728809575344562191022276525162495 rfl
  have hInt119 : (-365343416122787954619991705761989284459137020291689227202633603283257135593007170617219351327816555508857684619500315062458770340608429142952870634648760500436253832029 : Int) * 1099511627776 ≤ (-1810629745699 : Int) * 221856144312541756701979920685399696079322327111990963765492692524371447554516515234716473917100124849972393987478788198187831709977996789415673856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32980557888067193574235089259972466100472709991214803244798717583707789848659128409442470838906549594275740627377544416055233489327382060606098511437808977723474837504 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082E2LogY) * q11EdgeS003G001082E2LogP6) / ((1 : Rat) - (q11EdgeS003G001082E2LogY ^ 2))))) + ((q11EdgeS003G001082E2LogUp - q11EdgeS003G001082E2LogDown) / q11EdgeS003G001082E2LogDown)) + ((q11EdgeS003G001082E2LogK : Rat) * L2.lo))) = N3.frac (-1810629745699) 1099511627776 := root129_rup_cert (-1810629745699 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G001082E2LogPositive.lo = N3.frac (-905314872857) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G001082E2LogPositive.hi = N3.frac (-1810629745699) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1810629745714 : Int) * 549755813888 = (-905314872857 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082E2LogY) * q11EdgeS003G001082E2LogP6) / ((1 : Rat) - (q11EdgeS003G001082E2LogY ^ 2))))) + ((q11EdgeS003G001082E2LogK : Rat) * L2.hi))) = q11EdgeS003G001082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1810629745699 : Int) * 1099511627776 = (-1810629745699 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G001082E2LogY * q11EdgeS003G001082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082E2LogY) * q11EdgeS003G001082E2LogP6) / ((1 : Rat) - (q11EdgeS003G001082E2LogY ^ 2))))) + ((q11EdgeS003G001082E2LogUp - q11EdgeS003G001082E2LogDown) / q11EdgeS003G001082E2LogDown)) + ((q11EdgeS003G001082E2LogK : Rat) * L2.lo))) = q11EdgeS003G001082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G001082E2LogValue : QI := ⟨((-905314872857 : Rat) / 549755813888), ((-1810629745699 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G001082E2LogValue_exact : logI q11EdgeS003G001082E2LogArgument = q11EdgeS003G001082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G001082E2LogArgument q11EdgeS003G001082E2LogK q11EdgeS003G001082E2LogPositive q11EdgeS003G001082E2LogValue q11EdgeS003G001082E2LogK_exact q11EdgeS003G001082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082E2LogArgument = N3.frac (4901353369642166467689891303776781302129921) (25438646296984620828154076727231648025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25438646296984620828154076727231648025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25438646296984620828154076727231648024999999 rfl
  have hInt7 : (0 : Int) * 25438646296984620828154076727231648025000000 < (4901353369642166467689891303776781302129921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4901353369642166467689891303776781302129920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G001082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082E2LogPositive.lo = N3.frac (-905314872857) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G001082E2LogPositive.hi = N3.frac (-1810629745699) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G001082E2LogValue.lo = N3.frac (-905314872857) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G001082E2LogValue.hi = N3.frac (-1810629745699) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-905314872857 : Int) * 549755813888 = (-905314872857 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G001082E2LogPositive.lo = q11EdgeS003G001082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1810629745699 : Int) * 1099511627776 = (-1810629745699 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G001082E2LogPositive.hi = q11EdgeS003G001082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G001082E2AtanMagnitude : Rat := ((1938092404212349932161 : Rat) / 1070117377850000000000)
def q11EdgeS003G001082E2AtanReduced : Rat := ((1070117377850000000000 : Rat) / 1938092404212349932161)
def q11EdgeS003G001082E2AtanRatio : Rat := ((202142351487650067839 : Rat) / 4946302186274699864322)
def q11EdgeS003G001082E2AtanDown : Rat := ((11233536567 : Rat) / 274877906944)
def q11EdgeS003G001082E2AtanUp : Rat := ((44934146269 : Rat) / 1099511627776)
def q11EdgeS003G001082E2AtanIndex : Nat := 2
theorem q11EdgeS003G001082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G001082E2AtanArgument = q11EdgeS003G001082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G001082E2AtanArgument = N3.frac (1938092404212349932161) (1070117377850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt5 : (0 : Int) * 1070117377850000000000 ≤ (1938092404212349932161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1938092404212349932161 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G001082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G001082E2AtanMagnitude = N3.frac (1938092404212349932161) (1070117377850000000000) := rfl
  have hInt8 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1938092404212349932161 : Int) * 1070117377850000000000 = (1938092404212349932161 : Int) * 1070117377850000000000 := rfl
  have hBridge11 : q11EdgeS003G001082E2AtanArgument = q11EdgeS003G001082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G001082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G001082E2AtanMagnitude = q11EdgeS003G001082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G001082E2AtanMagnitude = N3.frac (1938092404212349932161) (1070117377850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt5 : (1 : Int) * 1070117377850000000000 < (1938092404212349932161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 867975026362349932160 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G001082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1938092404212349932161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1938092404212349932161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1070117377850000000000 * (1938092404212349932161 : Int) = (1070117377850000000000 : Int) * 1 * (1938092404212349932161 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G001082E2AtanMagnitude) = N3.frac (1070117377850000000000) (1938092404212349932161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G001082E2AtanReduced = N3.frac (1070117377850000000000) (1938092404212349932161) := rfl
  have hInt14 : (1938092404212349932161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1938092404212349932161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1070117377850000000000 : Int) * 1938092404212349932161 = (1070117377850000000000 : Int) * 1938092404212349932161 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G001082E2AtanMagnitude) = q11EdgeS003G001082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G001082E2AtanIndex_exact : atIdx q11EdgeS003G001082E2AtanReduced = q11EdgeS003G001082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G001082E2AtanReduced = N3.frac (1070117377850000000000) (1938092404212349932161) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1938092404212349932161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1938092404212349932160 rfl
  have hInt12 : (1 : Int) * 1938092404212349932161 ≤ (1070117377850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6622846618587650067839 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G001082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1938092404212349932161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1938092404212349932160 rfl
  have hInt24 : (3 : Int) * 1938092404212349932161 ≤ (1070117377850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2746661810162950203517 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G001082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1938092404212349932161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1938092404212349932160 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1070117377850000000000 : Int) * 8 < (5 : Int) * 1938092404212349932161 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1129522998261749660804 rfl
  have hBridge37 : q11EdgeS003G001082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G001082E2AtanIndex]
theorem q11EdgeS003G001082E2AtanRatio_exact : (q11EdgeS003G001082E2AtanReduced - (q11EdgeS003G001082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G001082E2AtanReduced * ((q11EdgeS003G001082E2AtanIndex : Rat) / 4)) = q11EdgeS003G001082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G001082E2AtanReduced = N3.frac (1070117377850000000000) (1938092404212349932161) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G001082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G001082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G001082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G001082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1938092404212349932161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3876184808424699864322 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1070117377850000000000 : Int) * 2 - (1 : Int) * 1938092404212349932161) * (3876184808424699864322 : Int) = (202142351487650067839 : Int) * 1938092404212349932161 * 2 := rfl
  have hBridge16 : (q11EdgeS003G001082E2AtanReduced - ((q11EdgeS003G001082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (202142351487650067839) (3876184808424699864322) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1938092404212349932161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1938092404212349932161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1070117377850000000000 : Int) * (1 : Int) * (1938092404212349932161 : Int) = (535058688925000000000 : Int) * 1938092404212349932161 * 2 := rfl
  have hBridge22 : (q11EdgeS003G001082E2AtanReduced * ((q11EdgeS003G001082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (535058688925000000000) (1938092404212349932161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1938092404212349932161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1938092404212349932161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1938092404212349932161 + (535058688925000000000 : Int) * 1) * (1938092404212349932161 : Int) = (2473151093137349932161 : Int) * 1 * 1938092404212349932161 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G001082E2AtanReduced * ((q11EdgeS003G001082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2473151093137349932161) (1938092404212349932161) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3876184808424699864322 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1938092404212349932161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4946302186274699864322 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2473151093137349932161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (202142351487650067839 : Int) * 1938092404212349932161 * (4946302186274699864322 : Int) = (202142351487650067839 : Int) * 3876184808424699864322 * (2473151093137349932161 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G001082E2AtanReduced - ((q11EdgeS003G001082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082E2AtanReduced * ((q11EdgeS003G001082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (202142351487650067839) (4946302186274699864322) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G001082E2AtanRatio = N3.frac (202142351487650067839) (4946302186274699864322) := rfl
  have hInt35 : (4946302186274699864322 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4946302186274699864322 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (202142351487650067839 : Int) * 4946302186274699864322 = (202142351487650067839 : Int) * 4946302186274699864322 := rfl
  have hBridge38 : ((q11EdgeS003G001082E2AtanReduced - ((q11EdgeS003G001082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082E2AtanReduced * ((q11EdgeS003G001082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G001082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G001082E2AtanDown_exact : rdn q11EdgeS003G001082E2AtanRatio = q11EdgeS003G001082E2AtanDown := by
  have hBridge1 : q11EdgeS003G001082E2AtanRatio = N3.frac (202142351487650067839) (4946302186274699864322) := rfl
  have hInt2 : 0 < (4946302186274699864322 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (44934146268 : Int) * 4946302186274699864322 ≤ (202142351487650067839 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2858915519491214045768 rfl
  have hInt4 : (202142351487650067839 : Int) * 1099511627776 < ((44934146268 : Int)+1) * 4946302186274699864322 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2087386666783485818553 rfl
  have hBridge5 : (rdn q11EdgeS003G001082E2AtanRatio) = N3.frac (44934146268) 1099511627776 := root129_rdn_cert (44934146268 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082E2AtanDown = N3.frac (11233536567) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44934146268 : Int) * 274877906944 = (11233536567 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G001082E2AtanRatio) = q11EdgeS003G001082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G001082E2AtanUp_exact : rup q11EdgeS003G001082E2AtanRatio = q11EdgeS003G001082E2AtanUp := by
  have hBridge1 : q11EdgeS003G001082E2AtanRatio = N3.frac (202142351487650067839) (4946302186274699864322) := rfl
  have hInt2 : 0 < (4946302186274699864322 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((44934146269 : Int)-1) * 4946302186274699864322 < (202142351487650067839 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2858915519491214045767 rfl
  have hInt4 : (202142351487650067839 : Int) * 1099511627776 ≤ (44934146269 : Int) * 4946302186274699864322 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2087386666783485818554 rfl
  have hBridge5 : (rup q11EdgeS003G001082E2AtanRatio) = N3.frac (44934146269) 1099511627776 := root129_rup_cert (44934146269 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082E2AtanUp = N3.frac (44934146269) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44934146269 : Int) * 1099511627776 = (44934146269 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G001082E2AtanRatio) = q11EdgeS003G001082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G001082E2AtanH0 : Rat := ((86143952357336558526151647869642429097801549096837034583187622190767988318047099583722843599047748790432901596560167 : Rat) / (35 * 2 ^ 380))
def q11EdgeS003G001082E2AtanH1 : Rat := ((1139598390014777585500836590836245224790008618541919347814069758801226615150160482415283008411 : Rat) / (105 * 2 ^ 304))
def q11EdgeS003G001082E2AtanH2 : Rat := ((3015916544892073390117524254842523086810906194891115761868914943784647 : Rat) / (35 * 2 ^ 228))
def q11EdgeS003G001082E2AtanH3 : Rat := ((5701584930444337923108393624227947712693228181 : Rat) / (7 * 2 ^ 152))
def q11EdgeS003G001082E2AtanH4 : Rat := ((75454615444621674754645 : Rat) / (9 * 2 ^ 76))
def q11EdgeS003G001082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082E2AtanP1 : Rat := ((126192343802126145489 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G001082E2AtanP2 : Rat := ((15924507634274005005037934731040395049121 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G001082E2AtanP3 : Rat := ((2009550942263887723069825529152834890928773084010266547565169 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G001082E2AtanP4 : Rat := ((253589943394051067545036678910878854081544572224519856812855905602895488002872641 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G001082E2AtanP5 : Rat := ((32001109321543800304603317595428347953614212401811505791242282288454513198431885767841737084703666449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G001082E2AtanP6 : Rat := ((4038294989553679009024042778156432562868465452999920520548536504107649854391816309716348385981194808221299877522301998561 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G001082E2AtanH6_exact : hsum (-q11EdgeS003G001082E2AtanDown ^ 2) 6 0 = q11EdgeS003G001082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G001082E2AtanDown = N3.frac (11233536567) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11233536567 : Int) * (11233536567 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (126192343802126145489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanDown) = N3.frac (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082E2AtanDown ^ 2) = (q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanDown) := pow_two q11EdgeS003G001082E2AtanDown
  have hBridge8 : (q11EdgeS003G001082E2AtanDown ^ 2) = N3.frac (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082E2AtanDown ^ 2)) = N3.frac (-126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G001082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G001082E2AtanH5_exact : hsum (-q11EdgeS003G001082E2AtanDown ^ 2) 5 1 = q11EdgeS003G001082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G001082E2AtanDown = N3.frac (11233536567) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11233536567 : Int) * (11233536567 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (126192343802126145489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanDown) = N3.frac (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082E2AtanDown ^ 2) = (q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanDown) := pow_two q11EdgeS003G001082E2AtanDown
  have hBridge8 : (q11EdgeS003G001082E2AtanDown ^ 2) = N3.frac (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082E2AtanDown ^ 2)) = N3.frac (-126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-126192343802126145489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082E2AtanDown ^ 2)) * q11EdgeS003G001082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082E2AtanDown ^ 2)) * q11EdgeS003G001082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082E2AtanDown ^ 2)) * q11EdgeS003G001082E2AtanH6)) = q11EdgeS003G001082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082E2AtanDown ^ 2) 5 0 q11EdgeS003G001082E2AtanH6 q11EdgeS003G001082E2AtanH5 q11EdgeS003G001082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d42d54464b5e17a7 : q11EdgeS003G001082E2AtanH4 = N3.frac (75454615444621674754645) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G001082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082E2AtanH4_exact : hsum (-q11EdgeS003G001082E2AtanDown ^ 2) 4 2 = q11EdgeS003G001082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G001082E2AtanDown = N3.frac (11233536567) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11233536567 : Int) * (11233536567 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (126192343802126145489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanDown) = N3.frac (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082E2AtanDown ^ 2) = (q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanDown) := pow_two q11EdgeS003G001082E2AtanDown
  have hBridge8 : (q11EdgeS003G001082E2AtanDown ^ 2) = N3.frac (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082E2AtanDown ^ 2)) = N3.frac (-126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082E2AtanH4 = N3.frac (75454615444621674754645) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d42d54464b5e17a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-126192343802126145489 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-11472031254738740499 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082E2AtanDown ^ 2)) * q11EdgeS003G001082E2AtanH5) = N3.frac (-11472031254738740499) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-11472031254738740499 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (75454615444621674754645 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082E2AtanDown ^ 2)) * q11EdgeS003G001082E2AtanH5)) = N3.frac (75454615444621674754645) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (75454615444621674754645 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (75454615444621674754645 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082E2AtanDown ^ 2)) * q11EdgeS003G001082E2AtanH5)) = q11EdgeS003G001082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082E2AtanDown ^ 2) 4 1 q11EdgeS003G001082E2AtanH5 q11EdgeS003G001082E2AtanH4 q11EdgeS003G001082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8b16c2289ff872f7 : q11EdgeS003G001082E2AtanH3 = N3.frac (5701584930444337923108393624227947712693228181) (((7 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G001082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082E2AtanH3_exact : hsum (-q11EdgeS003G001082E2AtanDown ^ 2) 3 3 = q11EdgeS003G001082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G001082E2AtanDown = N3.frac (11233536567) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11233536567 : Int) * (11233536567 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (126192343802126145489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanDown) = N3.frac (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082E2AtanDown ^ 2) = (q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanDown) := pow_two q11EdgeS003G001082E2AtanDown
  have hBridge8 : (q11EdgeS003G001082E2AtanDown ^ 2) = N3.frac (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082E2AtanDown ^ 2)) = N3.frac (-126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082E2AtanH3 = N3.frac (5701584930444337923108393624227947712693228181) (((7 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8b16c2289ff872f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082E2AtanH4 = N3.frac (75454615444621674754645) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d42d54464b5e17a7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-126192343802126145489 : Int) * (75454615444621674754645 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (-1057977197071657303535750510004690405394045 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082E2AtanDown ^ 2)) * q11EdgeS003G001082E2AtanH4) = N3.frac (-1057977197071657303535750510004690405394045) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 152 : Nat) : Int) + (-1057977197071657303535750510004690405394045 : Int) * 7) * (((7 * 2 ^ 152 : Nat) : Int) : Int) = (5701584930444337923108393624227947712693228181 : Int) * 7 * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082E2AtanDown ^ 2)) * q11EdgeS003G001082E2AtanH4)) = N3.frac (5701584930444337923108393624227947712693228181) (((7 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (5701584930444337923108393624227947712693228181 : Int) * ((7 * 2 ^ 152 : Nat) : Int) = (5701584930444337923108393624227947712693228181 : Int) * ((7 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082E2AtanDown ^ 2)) * q11EdgeS003G001082E2AtanH4)) = q11EdgeS003G001082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082E2AtanDown ^ 2) 3 2 q11EdgeS003G001082E2AtanH4 q11EdgeS003G001082E2AtanH3 q11EdgeS003G001082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e50a9ab212243d06 : q11EdgeS003G001082E2AtanH2 = N3.frac (3015916544892073390117524254842523086810906194891115761868914943784647) (((35 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G001082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082E2AtanH2_exact : hsum (-q11EdgeS003G001082E2AtanDown ^ 2) 2 4 = q11EdgeS003G001082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G001082E2AtanDown = N3.frac (11233536567) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11233536567 : Int) * (11233536567 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (126192343802126145489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanDown) = N3.frac (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082E2AtanDown ^ 2) = (q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanDown) := pow_two q11EdgeS003G001082E2AtanDown
  have hBridge8 : (q11EdgeS003G001082E2AtanDown ^ 2) = N3.frac (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082E2AtanDown ^ 2)) = N3.frac (-126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082E2AtanH2 = N3.frac (3015916544892073390117524254842523086810906194891115761868914943784647) (((35 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e50a9ab212243d06
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082E2AtanH3 = N3.frac (5701584930444337923108393624227947712693228181) (((7 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8b16c2289ff872f7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-126192343802126145489 : Int) * (5701584930444337923108393624227947712693228181 : Int) * (((7 * 2 ^ 228 : Nat) : Int) : Int) = (-719496365759653377036286980735109727290796086685671202937880825509 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((7 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082E2AtanDown ^ 2)) * q11EdgeS003G001082E2AtanH3) = N3.frac (-719496365759653377036286980735109727290796086685671202937880825509) (((7 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 228 : Nat) : Int) + (-719496365759653377036286980735109727290796086685671202937880825509 : Int) * 5) * (((35 * 2 ^ 228 : Nat) : Int) : Int) = (3015916544892073390117524254842523086810906194891115761868914943784647 : Int) * 5 * ((7 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082E2AtanDown ^ 2)) * q11EdgeS003G001082E2AtanH3)) = N3.frac (3015916544892073390117524254842523086810906194891115761868914943784647) (((35 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (3015916544892073390117524254842523086810906194891115761868914943784647 : Int) * ((35 * 2 ^ 228 : Nat) : Int) = (3015916544892073390117524254842523086810906194891115761868914943784647 : Int) * ((35 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082E2AtanDown ^ 2)) * q11EdgeS003G001082E2AtanH3)) = q11EdgeS003G001082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082E2AtanDown ^ 2) 2 3 q11EdgeS003G001082E2AtanH3 q11EdgeS003G001082E2AtanH2 q11EdgeS003G001082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d956de9a6b818647 : q11EdgeS003G001082E2AtanH1 = N3.frac (1139598390014777585500836590836245224790008618541919347814069758801226615150160482415283008411) (((105 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G001082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082E2AtanH1_exact : hsum (-q11EdgeS003G001082E2AtanDown ^ 2) 1 5 = q11EdgeS003G001082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G001082E2AtanDown = N3.frac (11233536567) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11233536567 : Int) * (11233536567 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (126192343802126145489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanDown) = N3.frac (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082E2AtanDown ^ 2) = (q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanDown) := pow_two q11EdgeS003G001082E2AtanDown
  have hBridge8 : (q11EdgeS003G001082E2AtanDown ^ 2) = N3.frac (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082E2AtanDown ^ 2)) = N3.frac (-126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082E2AtanH1 = N3.frac (1139598390014777585500836590836245224790008618541919347814069758801226615150160482415283008411) (((105 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d956de9a6b818647
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082E2AtanH2 = N3.frac (3015916544892073390117524254842523086810906194891115761868914943784647) (((35 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e50a9ab212243d06
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-126192343802126145489 : Int) * (3015916544892073390117524254842523086810906194891115761868914943784647 : Int) * (((35 * 2 ^ 304 : Nat) : Int) : Int) = (-380585577511540936497664891002181799604560637001650847389630945742304239102691015806507383 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((35 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082E2AtanDown ^ 2)) * q11EdgeS003G001082E2AtanH2) = N3.frac (-380585577511540936497664891002181799604560637001650847389630945742304239102691015806507383) (((35 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 304 : Nat) : Int) + (-380585577511540936497664891002181799604560637001650847389630945742304239102691015806507383 : Int) * 3) * (((105 * 2 ^ 304 : Nat) : Int) : Int) = (1139598390014777585500836590836245224790008618541919347814069758801226615150160482415283008411 : Int) * 3 * ((35 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082E2AtanDown ^ 2)) * q11EdgeS003G001082E2AtanH2)) = N3.frac (1139598390014777585500836590836245224790008618541919347814069758801226615150160482415283008411) (((105 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (1139598390014777585500836590836245224790008618541919347814069758801226615150160482415283008411 : Int) * ((105 * 2 ^ 304 : Nat) : Int) = (1139598390014777585500836590836245224790008618541919347814069758801226615150160482415283008411 : Int) * ((105 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082E2AtanDown ^ 2)) * q11EdgeS003G001082E2AtanH2)) = q11EdgeS003G001082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082E2AtanDown ^ 2) 1 4 q11EdgeS003G001082E2AtanH2 q11EdgeS003G001082E2AtanH1 q11EdgeS003G001082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2337936951c19675 : q11EdgeS003G001082E2AtanH0 = N3.frac (86143952357336558526151647869642429097801549096837034583187622190767988318047099583722843599047748790432901596560167) (((35 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G001082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082E2AtanH0_exact : hsum (-q11EdgeS003G001082E2AtanDown ^ 2) 0 6 = q11EdgeS003G001082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G001082E2AtanDown = N3.frac (11233536567) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11233536567 : Int) * (11233536567 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (126192343802126145489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanDown) = N3.frac (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082E2AtanDown ^ 2) = (q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanDown) := pow_two q11EdgeS003G001082E2AtanDown
  have hBridge8 : (q11EdgeS003G001082E2AtanDown ^ 2) = N3.frac (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082E2AtanDown ^ 2)) = N3.frac (-126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082E2AtanH0 = N3.frac (86143952357336558526151647869642429097801549096837034583187622190767988318047099583722843599047748790432901596560167) (((35 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2337936951c19675
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082E2AtanH1 = N3.frac (1139598390014777585500836590836245224790008618541919347814069758801226615150160482415283008411) (((105 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d956de9a6b818647
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-126192343802126145489 : Int) * (1139598390014777585500836590836245224790008618541919347814069758801226615150160482415283008411 : Int) * (((35 * 2 ^ 380 : Nat) : Int) : Int) = (-47936197276364750708752349421726100810380557306130002949269631019528057103048628745863833513004173831597132235993 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((105 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082E2AtanDown ^ 2)) * q11EdgeS003G001082E2AtanH1) = N3.frac (-47936197276364750708752349421726100810380557306130002949269631019528057103048628745863833513004173831597132235993) (((35 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 380 : Nat) : Int) + (-47936197276364750708752349421726100810380557306130002949269631019528057103048628745863833513004173831597132235993 : Int) * 1) * (((35 * 2 ^ 380 : Nat) : Int) : Int) = (86143952357336558526151647869642429097801549096837034583187622190767988318047099583722843599047748790432901596560167 : Int) * 1 * ((35 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082E2AtanDown ^ 2)) * q11EdgeS003G001082E2AtanH1)) = N3.frac (86143952357336558526151647869642429097801549096837034583187622190767988318047099583722843599047748790432901596560167) (((35 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (86143952357336558526151647869642429097801549096837034583187622190767988318047099583722843599047748790432901596560167 : Int) * ((35 * 2 ^ 380 : Nat) : Int) = (86143952357336558526151647869642429097801549096837034583187622190767988318047099583722843599047748790432901596560167 : Int) * ((35 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082E2AtanDown ^ 2)) * q11EdgeS003G001082E2AtanH1)) = q11EdgeS003G001082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082E2AtanDown ^ 2) 0 5 q11EdgeS003G001082E2AtanH1 q11EdgeS003G001082E2AtanH0 q11EdgeS003G001082E2AtanH1_exact hBridge33
theorem q11EdgeS003G001082E2AtanP0_exact : (q11EdgeS003G001082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G001082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G001082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_194f684e3130d602 : q11EdgeS003G001082E2AtanP1 = N3.frac (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G001082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082E2AtanP1_exact : (q11EdgeS003G001082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G001082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G001082E2AtanP1 = N3.frac (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_194f684e3130d602
  have hBridge2 : q11EdgeS003G001082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082E2AtanDown = N3.frac (11233536567) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11233536567 : Int) * (11233536567 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (126192343802126145489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanDown) = N3.frac (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082E2AtanDown ^ 2) = (q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanDown) := pow_two q11EdgeS003G001082E2AtanDown
  have hBridge10 : (q11EdgeS003G001082E2AtanDown ^ 2) = N3.frac (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (126192343802126145489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (126192343802126145489 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082E2AtanP0 * (q11EdgeS003G001082E2AtanDown ^ 2)) = N3.frac (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (126192343802126145489 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (126192343802126145489 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082E2AtanP0 * (q11EdgeS003G001082E2AtanDown ^ 2)) = q11EdgeS003G001082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082E2AtanDown ^ 2) 0 q11EdgeS003G001082E2AtanP0 q11EdgeS003G001082E2AtanP1 q11EdgeS003G001082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5a18879e554a4e69 : q11EdgeS003G001082E2AtanP2 = N3.frac (15924507634274005005037934731040395049121) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G001082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082E2AtanP2_exact : (q11EdgeS003G001082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G001082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G001082E2AtanP2 = N3.frac (15924507634274005005037934731040395049121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5a18879e554a4e69
  have hBridge2 : q11EdgeS003G001082E2AtanP1 = N3.frac (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_194f684e3130d602
  have hBridge3 : q11EdgeS003G001082E2AtanDown = N3.frac (11233536567) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11233536567 : Int) * (11233536567 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (126192343802126145489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanDown) = N3.frac (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082E2AtanDown ^ 2) = (q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanDown) := pow_two q11EdgeS003G001082E2AtanDown
  have hBridge10 : (q11EdgeS003G001082E2AtanDown ^ 2) = N3.frac (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (126192343802126145489 : Int) * (126192343802126145489 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (15924507634274005005037934731040395049121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082E2AtanP1 * (q11EdgeS003G001082E2AtanDown ^ 2)) = N3.frac (15924507634274005005037934731040395049121) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15924507634274005005037934731040395049121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (15924507634274005005037934731040395049121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082E2AtanP1 * (q11EdgeS003G001082E2AtanDown ^ 2)) = q11EdgeS003G001082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082E2AtanDown ^ 2) 1 q11EdgeS003G001082E2AtanP1 q11EdgeS003G001082E2AtanP2 q11EdgeS003G001082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a68f454f7a02490e : q11EdgeS003G001082E2AtanP3 = N3.frac (2009550942263887723069825529152834890928773084010266547565169) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G001082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082E2AtanP3_exact : (q11EdgeS003G001082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G001082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G001082E2AtanP3 = N3.frac (2009550942263887723069825529152834890928773084010266547565169) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a68f454f7a02490e
  have hBridge2 : q11EdgeS003G001082E2AtanP2 = N3.frac (15924507634274005005037934731040395049121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5a18879e554a4e69
  have hBridge3 : q11EdgeS003G001082E2AtanDown = N3.frac (11233536567) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11233536567 : Int) * (11233536567 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (126192343802126145489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanDown) = N3.frac (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082E2AtanDown ^ 2) = (q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanDown) := pow_two q11EdgeS003G001082E2AtanDown
  have hBridge10 : (q11EdgeS003G001082E2AtanDown ^ 2) = N3.frac (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15924507634274005005037934731040395049121 : Int) * (126192343802126145489 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (2009550942263887723069825529152834890928773084010266547565169 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082E2AtanP2 * (q11EdgeS003G001082E2AtanDown ^ 2)) = N3.frac (2009550942263887723069825529152834890928773084010266547565169) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2009550942263887723069825529152834890928773084010266547565169 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (2009550942263887723069825529152834890928773084010266547565169 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082E2AtanP2 * (q11EdgeS003G001082E2AtanDown ^ 2)) = q11EdgeS003G001082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082E2AtanDown ^ 2) 2 q11EdgeS003G001082E2AtanP2 q11EdgeS003G001082E2AtanP3 q11EdgeS003G001082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cff7c95e8aff9f00 : q11EdgeS003G001082E2AtanP4 = N3.frac (253589943394051067545036678910878854081544572224519856812855905602895488002872641) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G001082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082E2AtanP4_exact : (q11EdgeS003G001082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G001082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G001082E2AtanP4 = N3.frac (253589943394051067545036678910878854081544572224519856812855905602895488002872641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_cff7c95e8aff9f00
  have hBridge2 : q11EdgeS003G001082E2AtanP3 = N3.frac (2009550942263887723069825529152834890928773084010266547565169) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a68f454f7a02490e
  have hBridge3 : q11EdgeS003G001082E2AtanDown = N3.frac (11233536567) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11233536567 : Int) * (11233536567 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (126192343802126145489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanDown) = N3.frac (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082E2AtanDown ^ 2) = (q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanDown) := pow_two q11EdgeS003G001082E2AtanDown
  have hBridge10 : (q11EdgeS003G001082E2AtanDown ^ 2) = N3.frac (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2009550942263887723069825529152834890928773084010266547565169 : Int) * (126192343802126145489 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (253589943394051067545036678910878854081544572224519856812855905602895488002872641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082E2AtanP3 * (q11EdgeS003G001082E2AtanDown ^ 2)) = N3.frac (253589943394051067545036678910878854081544572224519856812855905602895488002872641) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (253589943394051067545036678910878854081544572224519856812855905602895488002872641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (253589943394051067545036678910878854081544572224519856812855905602895488002872641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082E2AtanP3 * (q11EdgeS003G001082E2AtanDown ^ 2)) = q11EdgeS003G001082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082E2AtanDown ^ 2) 3 q11EdgeS003G001082E2AtanP3 q11EdgeS003G001082E2AtanP4 q11EdgeS003G001082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ca77dd218086c33e : q11EdgeS003G001082E2AtanP5 = N3.frac (32001109321543800304603317595428347953614212401811505791242282288454513198431885767841737084703666449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G001082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082E2AtanP5_exact : (q11EdgeS003G001082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G001082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G001082E2AtanP5 = N3.frac (32001109321543800304603317595428347953614212401811505791242282288454513198431885767841737084703666449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ca77dd218086c33e
  have hBridge2 : q11EdgeS003G001082E2AtanP4 = N3.frac (253589943394051067545036678910878854081544572224519856812855905602895488002872641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_cff7c95e8aff9f00
  have hBridge3 : q11EdgeS003G001082E2AtanDown = N3.frac (11233536567) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11233536567 : Int) * (11233536567 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (126192343802126145489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanDown) = N3.frac (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082E2AtanDown ^ 2) = (q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanDown) := pow_two q11EdgeS003G001082E2AtanDown
  have hBridge10 : (q11EdgeS003G001082E2AtanDown ^ 2) = N3.frac (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (253589943394051067545036678910878854081544572224519856812855905602895488002872641 : Int) * (126192343802126145489 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (32001109321543800304603317595428347953614212401811505791242282288454513198431885767841737084703666449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082E2AtanP4 * (q11EdgeS003G001082E2AtanDown ^ 2)) = N3.frac (32001109321543800304603317595428347953614212401811505791242282288454513198431885767841737084703666449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32001109321543800304603317595428347953614212401811505791242282288454513198431885767841737084703666449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (32001109321543800304603317595428347953614212401811505791242282288454513198431885767841737084703666449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082E2AtanP4 * (q11EdgeS003G001082E2AtanDown ^ 2)) = q11EdgeS003G001082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082E2AtanDown ^ 2) 4 q11EdgeS003G001082E2AtanP4 q11EdgeS003G001082E2AtanP5 q11EdgeS003G001082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_14c7cb26061e6509 : q11EdgeS003G001082E2AtanP6 = N3.frac (4038294989553679009024042778156432562868465452999920520548536504107649854391816309716348385981194808221299877522301998561) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G001082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082E2AtanP6_exact : (q11EdgeS003G001082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G001082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G001082E2AtanP6 = N3.frac (4038294989553679009024042778156432562868465452999920520548536504107649854391816309716348385981194808221299877522301998561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_14c7cb26061e6509
  have hBridge2 : q11EdgeS003G001082E2AtanP5 = N3.frac (32001109321543800304603317595428347953614212401811505791242282288454513198431885767841737084703666449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ca77dd218086c33e
  have hBridge3 : q11EdgeS003G001082E2AtanDown = N3.frac (11233536567) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11233536567 : Int) * (11233536567 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (126192343802126145489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanDown) = N3.frac (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082E2AtanDown ^ 2) = (q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanDown) := pow_two q11EdgeS003G001082E2AtanDown
  have hBridge10 : (q11EdgeS003G001082E2AtanDown ^ 2) = N3.frac (126192343802126145489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32001109321543800304603317595428347953614212401811505791242282288454513198431885767841737084703666449 : Int) * (126192343802126145489 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (4038294989553679009024042778156432562868465452999920520548536504107649854391816309716348385981194808221299877522301998561 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082E2AtanP5 * (q11EdgeS003G001082E2AtanDown ^ 2)) = N3.frac (4038294989553679009024042778156432562868465452999920520548536504107649854391816309716348385981194808221299877522301998561) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4038294989553679009024042778156432562868465452999920520548536504107649854391816309716348385981194808221299877522301998561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (4038294989553679009024042778156432562868465452999920520548536504107649854391816309716348385981194808221299877522301998561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082E2AtanP5 * (q11EdgeS003G001082E2AtanDown ^ 2)) = q11EdgeS003G001082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082E2AtanDown ^ 2) 5 q11EdgeS003G001082E2AtanP5 q11EdgeS003G001082E2AtanP6 q11EdgeS003G001082E2AtanP5_exact hBridge19
def q11EdgeS003G001082E2AtanSeries : QI := ⟨((950526698303912700477582205316936524547729431117346757508551318846918995877658925489043250351479696511046076270748634724460430529366633627980169166107 : Rat) / (455 * 2 ^ 494)), ((950526698325078247304573688313622364841061650299203576819436336183873881575095321764839521940726964160022660714060783028951609800149221347057669554917 : Rat) / (455 * 2 ^ 494))⟩
def q11EdgeS003G001082E2AtanShifted : QI := ⟨((1119654007612716800285353143711946783109962976929848737823041886679252207018640972644889007750668233593630704845576929984294281030006194350815616002392541049581552683 : Rat) / (43392181396484375 * 2 ^ 494)), ((223930801522947060825546413890050517546912815564244675314884469996430929597910956118902703947252439268099764488172500086285579005125993968485202941423673919721579921 : Rat) / (8678436279296875 * 2 ^ 494))⟩
def q11EdgeS003G001082E2AtanPositive : QI := ⟨((473304253472744382205124281579346923063881074026098361658464973794235367455678456920968411559643646889071553115615884630942533054878180602573275437422963733363284591 : Rat) / (8678436279296875 * 2 ^ 494)), ((2366521267365740414879097174184991798578995742424646842896171052234333667887125752059384883386648082794997283774098500218078476564235303609300438617888117292517473237 : Rat) / (43392181396484375 * 2 ^ 494))⟩
def q11EdgeS003G001082E2AtanValue : QI := ⟨((1172413733049 : Rat) / 1099511627776), ((1172413733051 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a878326830d5b6a0 : q11EdgeS003G001082E2AtanSeries.lo = N3.frac (950526698303912700477582205316936524547729431117346757508551318846918995877658925489043250351479696511046076270748634724460430529366633627980169166107) (((455 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G001082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c9f37f5f7c08e2d : q11EdgeS003G001082E2AtanSeries.hi = N3.frac (950526698325078247304573688313622364841061650299203576819436336183873881575095321764839521940726964160022660714060783028951609800149221347057669554917) (((455 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G001082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082E2AtanSeries_exact : atser q11EdgeS003G001082E2AtanRatio = q11EdgeS003G001082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G001082E2AtanRatio q11EdgeS003G001082E2AtanDown q11EdgeS003G001082E2AtanUp q11EdgeS003G001082E2AtanH0 q11EdgeS003G001082E2AtanP6 q11EdgeS003G001082E2AtanSeries
    q11EdgeS003G001082E2AtanDown_exact q11EdgeS003G001082E2AtanUp_exact q11EdgeS003G001082E2AtanH0_exact q11EdgeS003G001082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082E2AtanDown = N3.frac (11233536567) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G001082E2AtanUp = N3.frac (44934146269) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G001082E2AtanH0 = N3.frac (86143952357336558526151647869642429097801549096837034583187622190767988318047099583722843599047748790432901596560167) (((35 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2337936951c19675
  have hBridge7 : q11EdgeS003G001082E2AtanP6 = N3.frac (4038294989553679009024042778156432562868465452999920520548536504107649854391816309716348385981194808221299877522301998561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_14c7cb26061e6509
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (11233536567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11233536567 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G001082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (11233536567 : Int) * (86143952357336558526151647869642429097801549096837034583187622190767988318047099583722843599047748790432901596560167 : Int) * (((35 * 2 ^ 418 : Nat) : Int) : Int) = (967701238832046080929460162130935876484858521088564652030081757301772846583810919202041041563124772416358019844871317410126689 : Int) * 274877906944 * ((35 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanH0) = N3.frac (967701238832046080929460162130935876484858521088564652030081757301772846583810919202041041563124772416358019844871317410126689) (((35 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11233536567 : Int) * (4038294989553679009024042778156432562868465452999920520548536504107649854391816309716348385981194808221299877522301998561 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (45364334433484136157251907530592554041252433077450827015675659717227630343742694060745596991631182052504524402419400858852174880087 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanP6) = N3.frac (45364334433484136157251907530592554041252433077450827015675659717227630343742694060745596991631182052504524402419400858852174880087) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (45364334433484136157251907530592554041252433077450827015675659717227630343742694060745596991631182052504524402419400858852174880087 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (45364334433484136157251907530592554041252433077450827015675659717227630343742694060745596991631182052504524402419400858852174880087 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanP6) / (13 : Rat)) = N3.frac (45364334433484136157251907530592554041252433077450827015675659717227630343742694060745596991631182052504524402419400858852174880087) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((967701238832046080929460162130935876484858521088564652030081757301772846583810919202041041563124772416358019844871317410126689 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (45364334433484136157251907530592554041252433077450827015675659717227630343742694060745596991631182052504524402419400858852174880087 : Int) * ((35 * 2 ^ 418 : Nat) : Int)) * (((455 * 2 ^ 494 : Nat) : Int) : Int) = (950526698303912700477582205316936524547729431117346757508551318846918995877658925489043250351479696511046076270748634724460430529366633627980169166107 : Int) * ((35 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanH0) - ((q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanP6) / (13 : Rat))) = N3.frac (950526698303912700477582205316936524547729431117346757508551318846918995877658925489043250351479696511046076270748634724460430529366633627980169166107) (((455 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((967701238832046080929460162130935876484858521088564652030081757301772846583810919202041041563124772416358019844871317410126689 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (45364334433484136157251907530592554041252433077450827015675659717227630343742694060745596991631182052504524402419400858852174880087 : Int) * ((35 * 2 ^ 418 : Nat) : Int)) * (((455 * 2 ^ 494 : Nat) : Int) : Int) = (950526698303912703653085615660826055555362958258825540396221634268476886974955105694977374413468280763237865684931378399777138698724693747632410772197 : Int) * ((35 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanH0) + ((q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanP6) / (13 : Rat))) = N3.frac (950526698303912703653085615660826055555362958258825540396221634268476886974955105694977374413468280763237865684931378399777138698724693747632410772197) (((455 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((44934146269 : Int) * 274877906944 - (11233536567 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G001082E2AtanUp - q11EdgeS003G001082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((950526698303912703653085615660826055555362958258825540396221634268476886974955105694977374413468280763237865684931378399777138698724693747632410772197 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 494 : Nat) : Int)) * (((455 * 2 ^ 494 : Nat) : Int) : Int) = (950526698325078247304573688313622364841061650299203576819436336183873881575095321764839521940726964160022660714060783028951609800149221347057669554917 : Int) * ((455 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanH0) + ((q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G001082E2AtanUp - q11EdgeS003G001082E2AtanDown)) = N3.frac (950526698325078247304573688313622364841061650299203576819436336183873881575095321764839521940726964160022660714060783028951609800149221347057669554917) (((455 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G001082E2AtanSeries.lo = N3.frac (950526698303912700477582205316936524547729431117346757508551318846918995877658925489043250351479696511046076270748634724460430529366633627980169166107) (((455 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a878326830d5b6a0
  have hBridge52 : q11EdgeS003G001082E2AtanSeries.hi = N3.frac (950526698325078247304573688313622364841061650299203576819436336183873881575095321764839521940726964160022660714060783028951609800149221347057669554917) (((455 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1c9f37f5f7c08e2d
  have hInt53 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (950526698303912700477582205316936524547729431117346757508551318846918995877658925489043250351479696511046076270748634724460430529366633627980169166107 : Int) * ((455 * 2 ^ 494 : Nat) : Int) = (950526698303912700477582205316936524547729431117346757508551318846918995877658925489043250351479696511046076270748634724460430529366633627980169166107 : Int) * ((455 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanH0) - ((q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanP6) / (13 : Rat))) = q11EdgeS003G001082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (950526698325078247304573688313622364841061650299203576819436336183873881575095321764839521940726964160022660714060783028951609800149221347057669554917 : Int) * ((455 * 2 ^ 494 : Nat) : Int) = (950526698325078247304573688313622364841061650299203576819436336183873881575095321764839521940726964160022660714060783028951609800149221347057669554917 : Int) * ((455 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanH0) + ((q11EdgeS003G001082E2AtanDown * q11EdgeS003G001082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G001082E2AtanUp - q11EdgeS003G001082E2AtanDown)) = q11EdgeS003G001082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d40acfd3e4533cb0 : q11EdgeS003G001082E2AtanShifted.lo = N3.frac (1119654007612716800285353143711946783109962976929848737823041886679252207018640972644889007750668233593630704845576929984294281030006194350815616002392541049581552683) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G001082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_86c45d8b901a1637 : q11EdgeS003G001082E2AtanShifted.hi = N3.frac (223930801522947060825546413890050517546912815564244675314884469996430929597910956118902703947252439268099764488172500086285579005125993968485202941423673919721579921) (((8678436279296875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G001082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082E2AtanShifted_exact : atanS q11EdgeS003G001082E2AtanReduced = q11EdgeS003G001082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G001082E2AtanReduced q11EdgeS003G001082E2AtanRatio q11EdgeS003G001082E2AtanIndex q11EdgeS003G001082E2AtanSeries q11EdgeS003G001082E2AtanShifted
    q11EdgeS003G001082E2AtanIndex_exact q11EdgeS003G001082E2AtanRatio_exact q11EdgeS003G001082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G001082E2AtanSeries.lo = N3.frac (950526698303912700477582205316936524547729431117346757508551318846918995877658925489043250351479696511046076270748634724460430529366633627980169166107) (((455 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a878326830d5b6a0
  have hBridge9 : q11EdgeS003G001082E2AtanSeries.hi = N3.frac (950526698325078247304573688313622364841061650299203576819436336183873881575095321764839521940726964160022660714060783028951609800149221347057669554917) (((455 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1c9f37f5f7c08e2d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt12 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((463647609000806116214 : Int) * ((455 * 2 ^ 494 : Nat) : Int) + (950526698303912700477582205316936524547729431117346757508551318846918995877658925489043250351479696511046076270748634724460430529366633627980169166107 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) = (1119654007612716800285353143711946783109962976929848737823041886679252207018640972644889007750668233593630704845576929984294281030006194350815616002392541049581552683 : Int) * 1000000000000000000000 * ((455 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G001082E2AtanSeries.lo) = N3.frac (1119654007612716800285353143711946783109962976929848737823041886679252207018640972644889007750668233593630704845576929984294281030006194350815616002392541049581552683) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt17 : (((8678436279296875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt18 : ((463647609000806116215 : Int) * ((455 * 2 ^ 494 : Nat) : Int) + (950526698325078247304573688313622364841061650299203576819436336183873881575095321764839521940726964160022660714060783028951609800149221347057669554917 : Int) * 1000000000000000000000) * (((8678436279296875 * 2 ^ 494 : Nat) : Int) : Int) = (223930801522947060825546413890050517546912815564244675314884469996430929597910956118902703947252439268099764488172500086285579005125993968485202941423673919721579921 : Int) * 1000000000000000000000 * ((455 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G001082E2AtanSeries.hi) = N3.frac (223930801522947060825546413890050517546912815564244675314884469996430929597910956118902703947252439268099764488172500086285579005125993968485202941423673919721579921) (((8678436279296875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G001082E2AtanShifted.lo = N3.frac (1119654007612716800285353143711946783109962976929848737823041886679252207018640972644889007750668233593630704845576929984294281030006194350815616002392541049581552683) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d40acfd3e4533cb0
  have hBridge21 : q11EdgeS003G001082E2AtanShifted.hi = N3.frac (223930801522947060825546413890050517546912815564244675314884469996430929597910956118902703947252439268099764488172500086285579005125993968485202941423673919721579921) (((8678436279296875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_86c45d8b901a1637
  have hInt22 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (1119654007612716800285353143711946783109962976929848737823041886679252207018640972644889007750668233593630704845576929984294281030006194350815616002392541049581552683 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) = (1119654007612716800285353143711946783109962976929848737823041886679252207018640972644889007750668233593630704845576929984294281030006194350815616002392541049581552683 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G001082E2AtanSeries.lo) = q11EdgeS003G001082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((8678436279296875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt27 : (((8678436279296875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt28 : (223930801522947060825546413890050517546912815564244675314884469996430929597910956118902703947252439268099764488172500086285579005125993968485202941423673919721579921 : Int) * ((8678436279296875 * 2 ^ 494 : Nat) : Int) = (223930801522947060825546413890050517546912815564244675314884469996430929597910956118902703947252439268099764488172500086285579005125993968485202941423673919721579921 : Int) * ((8678436279296875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G001082E2AtanSeries.hi) = q11EdgeS003G001082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G001082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_421c7177f4131085 : q11EdgeS003G001082E2AtanPositive.lo = N3.frac (473304253472744382205124281579346923063881074026098361658464973794235367455678456920968411559643646889071553115615884630942533054878180602573275437422963733363284591) (((8678436279296875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G001082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ae898733abf7e0cc : q11EdgeS003G001082E2AtanPositive.hi = N3.frac (2366521267365740414879097174184991798578995742424646842896171052234333667887125752059384883386648082794997283774098500218078476564235303609300438617888117292517473237) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G001082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082E2AtanPositive_exact : atanP q11EdgeS003G001082E2AtanMagnitude = q11EdgeS003G001082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G001082E2AtanMagnitude q11EdgeS003G001082E2AtanReduced q11EdgeS003G001082E2AtanShifted q11EdgeS003G001082E2AtanPositive
    q11EdgeS003G001082E2AtanReduced_exact q11EdgeS003G001082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082E2AtanMagnitude = N3.frac (1938092404212349932161) (1070117377850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt7 : (1 : Int) * 1070117377850000000000 < (1938092404212349932161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 867975026362349932160 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G001082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G001082E2AtanShifted.lo = N3.frac (1119654007612716800285353143711946783109962976929848737823041886679252207018640972644889007750668233593630704845576929984294281030006194350815616002392541049581552683) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d40acfd3e4533cb0
  have hBridge24 : q11EdgeS003G001082E2AtanShifted.hi = N3.frac (223930801522947060825546413890050517546912815564244675314884469996430929597910956118902703947252439268099764488172500086285579005125993968485202941423673919721579921) (((8678436279296875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_86c45d8b901a1637
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((8678436279296875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt32 : (((8678436279296875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((8678436279296875 * 2 ^ 494 : Nat) : Int) - (223930801522947060825546413890050517546912815564244675314884469996430929597910956118902703947252439268099764488172500086285579005125993968485202941423673919721579921 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 494 : Nat) : Int) : Int) = (473304253472744382205124281579346923063881074026098361658464973794235367455678456920968411559643646889071553115615884630942533054878180602573275437422963733363284591 : Int) * 100000000000000000000 * ((8678436279296875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082E2AtanShifted.hi) = N3.frac (473304253472744382205124281579346923063881074026098361658464973794235367455678456920968411559643646889071553115615884630942533054878180602573275437422963733363284591) (((8678436279296875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt42 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt43 : ((314159265358979323847 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) - (1119654007612716800285353143711946783109962976929848737823041886679252207018640972644889007750668233593630704845576929984294281030006194350815616002392541049581552683 : Int) * 200000000000000000000) * (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) = (2366521267365740414879097174184991798578995742424646842896171052234333667887125752059384883386648082794997283774098500218078476564235303609300438617888117292517473237 : Int) * 200000000000000000000 * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082E2AtanShifted.lo) = N3.frac (2366521267365740414879097174184991798578995742424646842896171052234333667887125752059384883386648082794997283774098500218078476564235303609300438617888117292517473237) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G001082E2AtanPositive.lo = N3.frac (473304253472744382205124281579346923063881074026098361658464973794235367455678456920968411559643646889071553115615884630942533054878180602573275437422963733363284591) (((8678436279296875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_421c7177f4131085
  have hBridge46 : q11EdgeS003G001082E2AtanPositive.hi = N3.frac (2366521267365740414879097174184991798578995742424646842896171052234333667887125752059384883386648082794997283774098500218078476564235303609300438617888117292517473237) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ae898733abf7e0cc
  have hInt47 : (((8678436279296875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (473304253472744382205124281579346923063881074026098361658464973794235367455678456920968411559643646889071553115615884630942533054878180602573275437422963733363284591 : Int) * ((8678436279296875 * 2 ^ 494 : Nat) : Int) = (473304253472744382205124281579346923063881074026098361658464973794235367455678456920968411559643646889071553115615884630942533054878180602573275437422963733363284591 : Int) * ((8678436279296875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082E2AtanShifted.hi) = q11EdgeS003G001082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt52 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt53 : (2366521267365740414879097174184991798578995742424646842896171052234333667887125752059384883386648082794997283774098500218078476564235303609300438617888117292517473237 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) = (2366521267365740414879097174184991798578995742424646842896171052234333667887125752059384883386648082794997283774098500218078476564235303609300438617888117292517473237 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082E2AtanShifted.lo) = q11EdgeS003G001082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G001082E2AtanValue_exact : atanI q11EdgeS003G001082E2AtanArgument = q11EdgeS003G001082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G001082E2AtanArgument q11EdgeS003G001082E2AtanMagnitude q11EdgeS003G001082E2AtanPositive q11EdgeS003G001082E2AtanValue
    q11EdgeS003G001082E2AtanMagnitude_exact q11EdgeS003G001082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082E2AtanArgument = N3.frac (1938092404212349932161) (1070117377850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt7 : (0 : Int) * 1070117377850000000000 ≤ (1938092404212349932161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1938092404212349932161 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G001082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082E2AtanPositive.lo = N3.frac (473304253472744382205124281579346923063881074026098361658464973794235367455678456920968411559643646889071553115615884630942533054878180602573275437422963733363284591) (((8678436279296875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_421c7177f4131085
  have hBridge10 : q11EdgeS003G001082E2AtanPositive.hi = N3.frac (2366521267365740414879097174184991798578995742424646842896171052234333667887125752059384883386648082794997283774098500218078476564235303609300438617888117292517473237) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ae898733abf7e0cc
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1172413733049 : Int) * ((8678436279296875 * 2 ^ 494 : Nat) : Int) ≤ (473304253472744382205124281579346923063881074026098361658464973794235367455678456920968411559643646889071553115615884630942533054878180602573275437422963733363284591 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 401117292642341031754916307253261338303329014780367377845902680202620005824618441012414719382795923284062749064351395696586236668201541624787495472479079804348399616 rfl
  have hInt13 : (473304253472744382205124281579346923063881074026098361658464973794235367455678456920968411559643646889071553115615884630942533054878180602573275437422963733363284591 : Int) * 1099511627776 < ((1172413733049 : Int)+1) * ((8678436279296875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 42756329355714113644654548857954495795299783629808207666883699994112538288816983098441304646544341365225142704473608496360272373697261442200638927520920195651600383 rfl
  have hBridge14 : (rdn q11EdgeS003G001082E2AtanPositive.lo) = N3.frac (1172413733049) 1099511627776 := root129_rdn_cert (1172413733049 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((43392181396484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt16 : ((1172413733051 : Int)-1) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) < (2366521267365740414879097174184991798578995742424646842896171052234333667887125752059384883386648082794997283774098500218078476564235303609300438617888117292517473237 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2005586810828697818747328455587175325147754669631483231663955691011073071229016533144761067664252127695180751568161026161853675675753837589325915743900943736385830911 rfl
  have hInt17 : (2366521267365740414879097174184991798578995742424646842896171052234333667887125752059384883386648082794997283774098500218078476564235303609300438617888117292517473237 : Int) * 1099511627776 ≤ (1172413733051 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 213781299161577908250525824968903845345389322419394695899976209972589649338160587409519052482449195551258707275963994802878869533740177745614756256099056263614169088 rfl
  have hBridge18 : (rup q11EdgeS003G001082E2AtanPositive.hi) = N3.frac (1172413733051) 1099511627776 := root129_rup_cert (1172413733051 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G001082E2AtanValue.lo = N3.frac (1172413733049) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G001082E2AtanValue.hi = N3.frac (1172413733051) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1172413733049 : Int) * 1099511627776 = (1172413733049 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G001082E2AtanPositive.lo) = q11EdgeS003G001082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1172413733051 : Int) * 1099511627776 = (1172413733051 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G001082E2AtanPositive.hi) = q11EdgeS003G001082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G001082E2 : EV := ⟨⟨((-260813720401 : Rat) / 549755813888), ((-260813720399 : Rat) / 549755813888)⟩, ⟨((-905314872857 : Rat) / 1099511627776), ((-1810629745699 : Rat) / 2199023255552)⟩, ⟨((1172413733049 : Rat) / 1099511627776), ((1172413733051 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G001082E2AtU_exact : edge q11EdgeS003G001082E2U q11EdgeS003G001082Y = q11EdgeS003G001082E2 := by
  refine q11Edge082_exact q11EdgeS003G001082E2U q11EdgeS003G001082Y q11EdgeS003G001082E2LogArgument q11EdgeS003G001082E2AtanArgument q11EdgeS003G001082E2LogValue q11EdgeS003G001082E2AtanValue q11EdgeS003G001082E2
    q11EdgeS003G001082E2LogArgument_exact q11EdgeS003G001082E2AtanArgument_exact q11EdgeS003G001082E2LogValue_exact q11EdgeS003G001082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082E2U = N3.frac (1938092404212349932161) (5043673888841805445000) := rfl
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
  have hInt18 : (0 : Int) * 5043673888841805445000 ≤ (1938092404212349932161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1938092404212349932161 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G001082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008734777768361089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008734777768361088 rfl
  have hInt22 : (0 : Int) * 1008734777768361089 ≤ (214023475570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214023475570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G001082E2LogValue.lo = N3.frac (-905314872857) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G001082E2LogValue.hi = N3.frac (-1810629745699) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-905314872857 : Int) * (1099511627776 : Int) = (-905314872857 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082E2LogValue.lo) = N3.frac (-905314872857) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1810629745699 : Int) * (2199023255552 : Int) = (-1810629745699 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082E2LogValue.hi) = N3.frac (-1810629745699) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G001082E2AtanValue.lo = N3.frac (1172413733049) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G001082E2AtanValue.hi = N3.frac (1172413733051) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-905314872857 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2004826500633 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2004826500633) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5545578087491761588190650040320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1938092404212349932161 : Int) * (-2004826500633 : Int) * (5545578087491761588190650040320000 : Int) = (-3885539012640443263135992573557913 : Int) * 5043673888841805445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082E2LogValue.lo) - (1 : Rat))) = N3.frac (-3885539012640443263135992573557913) (5545578087491761588190650040320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8664965761705877481547890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214023475570000000 : Int) * (1172413733049 : Int) * (8664965761705877481547890688 : Int) = (1960344234008946508694765625 : Int) * 1008734777768361089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G001082Y * q11EdgeS003G001082E2AtanValue.lo) = N3.frac (1960344234008946508694765625) (8664965761705877481547890688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5545578087491761588190650040320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8664965761705877481547890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5545578087491761588190650040320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3885539012640443263135992573557913 : Int) * 8664965761705877481547890688 + (1960344234008946508694765625 : Int) * 5545578087491761588190650040320000) * (5545578087491761588190650040320000 : Int) = (-2630918702874717497571342573557913 : Int) * 5545578087491761588190650040320000 * 8664965761705877481547890688 := rfl
  have hBridge57 : ((q11EdgeS003G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082E2AtanValue.lo)) = N3.frac (-2630918702874717497571342573557913) (5545578087491761588190650040320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1810629745699 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4009653001251 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4009653001251) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11091156174983523176381300080640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1938092404212349932161 : Int) * (-4009653001251 : Int) * (11091156174983523176381300080640000 : Int) = (-7771078025251815140208799898133411 : Int) * 5043673888841805445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082E2LogValue.hi) - (1 : Rat))) = N3.frac (-7771078025251815140208799898133411) (11091156174983523176381300080640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8664965761705877481547890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214023475570000000 : Int) * (1172413733051 : Int) * (8664965761705877481547890688 : Int) = (1960344234012290625500546875 : Int) * 1008734777768361089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G001082Y * q11EdgeS003G001082E2AtanValue.hi) = N3.frac (1960344234012290625500546875) (8664965761705877481547890688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11091156174983523176381300080640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8664965761705877481547890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11091156174983523176381300080640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7771078025251815140208799898133411 : Int) * 8664965761705877481547890688 + (1960344234012290625500546875 : Int) * 11091156174983523176381300080640000) * (11091156174983523176381300080640000 : Int) = (-5261837405716083139568099898133411 : Int) * 11091156174983523176381300080640000 * 8664965761705877481547890688 := rfl
  have hBridge77 : ((q11EdgeS003G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082E2AtanValue.hi)) = N3.frac (-5261837405716083139568099898133411) (11091156174983523176381300080640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5545578087491761588190650040320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-521627440802 : Int) * 5545578087491761588190650040320000 ≤ (-2630918702874717497571342573557913 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1874118155799606454529774701248512 rfl
  have hInt80 : (-2630918702874717497571342573557913 : Int) * 1099511627776 < ((-521627440802 : Int)+1) * 5545578087491761588190650040320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3671459931692155133660875339071487 rfl
  have hBridge81 : (rdn ((q11EdgeS003G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082E2AtanValue.lo))) = N3.frac (-521627440802) 1099511627776 := root129_rdn_cert (-521627440802 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11091156174983523176381300080640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-521627440798 : Int)-1) * 11091156174983523176381300080640000 < (-5261837405716083139568099898133411 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7145520798810930264649013410136063 rfl
  have hInt84 : (-5261837405716083139568099898133411 : Int) * 1099511627776 ≤ (-521627440798 : Int) * 11091156174983523176381300080640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3945635376172592911732286670503936 rfl
  have hBridge85 : (rup ((q11EdgeS003G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082E2AtanValue.hi))) = N3.frac (-521627440798) 1099511627776 := root129_rup_cert (-521627440798 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G001082E2.g.lo = N3.frac (-260813720401) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-521627440802 : Int) * 549755813888 = (-260813720401 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082E2AtanValue.lo))) = q11EdgeS003G001082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G001082E2.g.hi = N3.frac (-260813720399) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-521627440798 : Int) * 549755813888 = (-260813720399 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082E2AtanValue.hi))) = q11EdgeS003G001082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G001082E2.l.lo = N3.frac (-905314872857) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-905314872857 : Int) * 1099511627776 = (-905314872857 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082E2LogValue.lo) = q11EdgeS003G001082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G001082E2.l.hi = N3.frac (-1810629745699) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1810629745699 : Int) * 2199023255552 = (-1810629745699 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082E2LogValue.hi) = q11EdgeS003G001082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G001082E2.a.lo = N3.frac (1172413733049) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1172413733049 : Int) * 1099511627776 = (1172413733049 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G001082E2AtanValue.lo = q11EdgeS003G001082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G001082E2.a.hi = N3.frac (1172413733051) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1172413733051 : Int) * 1099511627776 = (1172413733051 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G001082E2AtanValue.hi = q11EdgeS003G001082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G001082E2_exact : edge (q11EdgeS003G001082X - 2) q11EdgeS003G001082Y = q11EdgeS003G001082E2 := by
  rw [q11EdgeS003G001082E2U_exact]
  exact q11EdgeS003G001082E2AtU_exact

end Li2Lean.P0.Q11Data
end
