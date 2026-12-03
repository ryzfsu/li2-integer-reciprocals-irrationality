/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G035.Coordinates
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
def q11EdgeS001G035082E2U : Rat := ((1995867812618773236329 : Rat) / 5016804105376814605000)
def q11EdgeS001G035082E2LogArgument : Rat := ((4424100370480413865417620602293064485396241 : Rat) / 25168323431725661139517896296541306025000000)
def q11EdgeS001G035082E2AtanArgument : Rat := ((1995867812618773236329 : Rat) / 663786144050000000000)
theorem q11EdgeS001G035082E2U_exact : q11EdgeS001G035082X - 2 = q11EdgeS001G035082E2U := by
  have hBridge1 : q11EdgeS001G035082X = N3.frac (12029476023372402446329) (5016804105376814605000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029476023372402446329 : Int) * 1 - (2 : Int) * 5016804105376814605000) * (5016804105376814605000 : Int) = (1995867812618773236329 : Int) * 5016804105376814605000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G035082X - (2 : Rat)) = N3.frac (1995867812618773236329) (5016804105376814605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G035082E2U = N3.frac (1995867812618773236329) (5016804105376814605000) := rfl
  have hInt9 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1995867812618773236329 : Int) * 5016804105376814605000 = (1995867812618773236329 : Int) * 5016804105376814605000 := rfl
  have hBridge12 : (q11EdgeS001G035082X - (2 : Rat)) = q11EdgeS001G035082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G035082E2LogArgument_exact : q11EdgeS001G035082E2U ^ 2 + q11EdgeS001G035082Y ^ 2 = q11EdgeS001G035082E2LogArgument := by
  have hBridge1 : q11EdgeS001G035082E2U = N3.frac (1995867812618773236329) (5016804105376814605000) := rfl
  have hInt2 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1995867812618773236329 : Int) * (1995867812618773236329 : Int) * (25168323431725661139517896296541306025000000 : Int) = (3983488325447646515015120602293064485396241 : Int) * 5016804105376814605000 * 5016804105376814605000 := rfl
  have hBridge6 : (q11EdgeS001G035082E2U * q11EdgeS001G035082E2U) = N3.frac (3983488325447646515015120602293064485396241) (25168323431725661139517896296541306025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082E2U ^ 2) = (q11EdgeS001G035082E2U * q11EdgeS001G035082E2U) := pow_two q11EdgeS001G035082E2U
  have hBridge8 : (q11EdgeS001G035082E2U ^ 2) = N3.frac (3983488325447646515015120602293064485396241) (25168323431725661139517896296541306025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
  have hInt10 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006732937269026445580715851861652241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132757228810000000 : Int) * (132757228810000000 : Int) * (1006732937269026445580715851861652241 : Int) = (17624481801310694016100000000000000 : Int) * 1003360821075362921 * 1003360821075362921 := rfl
  have hBridge14 : (q11EdgeS001G035082Y * q11EdgeS001G035082Y) = N3.frac (17624481801310694016100000000000000) (1006732937269026445580715851861652241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G035082Y ^ 2) = (q11EdgeS001G035082Y * q11EdgeS001G035082Y) := pow_two q11EdgeS001G035082Y
  have hBridge16 : (q11EdgeS001G035082Y ^ 2) = N3.frac (17624481801310694016100000000000000) (1006732937269026445580715851861652241) := hBridge15.trans hBridge14
  have hInt17 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006732937269026445580715851861652241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3983488325447646515015120602293064485396241 : Int) * 1006732937269026445580715851861652241 + (17624481801310694016100000000000000 : Int) * 25168323431725661139517896296541306025000000) * (25168323431725661139517896296541306025000000 : Int) = (4424100370480413865417620602293064485396241 : Int) * 25168323431725661139517896296541306025000000 * 1006732937269026445580715851861652241 := rfl
  have hBridge21 : ((q11EdgeS001G035082E2U ^ 2) + (q11EdgeS001G035082Y ^ 2)) = N3.frac (4424100370480413865417620602293064485396241) (25168323431725661139517896296541306025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G035082E2LogArgument = N3.frac (4424100370480413865417620602293064485396241) (25168323431725661139517896296541306025000000) := rfl
  have hInt23 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4424100370480413865417620602293064485396241 : Int) * 25168323431725661139517896296541306025000000 = (4424100370480413865417620602293064485396241 : Int) * 25168323431725661139517896296541306025000000 := rfl
  have hBridge26 : ((q11EdgeS001G035082E2U ^ 2) + (q11EdgeS001G035082Y ^ 2)) = q11EdgeS001G035082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G035082E2AtanArgument_exact : q11EdgeS001G035082E2U / q11EdgeS001G035082Y = q11EdgeS001G035082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G035082E2U = N3.frac (1995867812618773236329) (5016804105376814605000) := rfl
  have hBridge2 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (132757228810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1995867812618773236329 : Int) * 1003360821075362921 * (663786144050000000000 : Int) = (1995867812618773236329 : Int) * 5016804105376814605000 * (132757228810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G035082E2U / q11EdgeS001G035082Y) = N3.frac (1995867812618773236329) (663786144050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G035082E2AtanArgument = N3.frac (1995867812618773236329) (663786144050000000000) := rfl
  have hInt10 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1995867812618773236329 : Int) * 663786144050000000000 = (1995867812618773236329 : Int) * 663786144050000000000 := rfl
  have hBridge13 : (q11EdgeS001G035082E2U / q11EdgeS001G035082Y) = q11EdgeS001G035082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G035082E2LogK : Int := -2
def q11EdgeS001G035082E2LogDown : Rat := ((193272699033 : Rat) / 274877906944)
def q11EdgeS001G035082E2LogUp : Rat := ((773090796133 : Rat) / 1099511627776)
def q11EdgeS001G035082E2LogY : Rat := ((-81605207911 : Rat) / 468150605977)
theorem q11EdgeS001G035082E2LogK_exact : logRed q11EdgeS001G035082E2LogArgument = q11EdgeS001G035082E2LogK := by
  have hBridge1 : q11EdgeS001G035082E2LogArgument = N3.frac (4424100370480413865417620602293064485396241) (25168323431725661139517896296541306025000000) := rfl
  have hInt2 : (25168323431725661139517896296541306025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3963965654303388102353074983116778465477361 : Int) * 4424100370480413865417620602293064485396241 + (-696787847921137262125314432692924380506052 : Int) * 25168323431725661139517896296541306025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G035082E2LogArgument.num = (4424100370480413865417620602293064485396241 : Int) ∧ q11EdgeS001G035082E2LogArgument.den = (25168323431725661139517896296541306025000000 : Nat) := N3.canonical hInt2 (3963965654303388102353074983116778465477361) (-696787847921137262125314432692924380506052) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4424100370480413865417620602293064485396241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4424100370480413865417620602293064485396241 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4424100370480413865417620602293064485396241 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25168323431725661139517896296541306025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25168323431725661139517896296541306025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25168323431725661139517896296541306025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3146040428965707642439737037067663253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4424100370480413865417620602293064485396241 : Int) * 8 * (3146040428965707642439737037067663253125000 : Int) = (4424100370480413865417620602293064485396241 : Int) * 25168323431725661139517896296541306025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G035082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4424100370480413865417620602293064485396241) (3146040428965707642439737037067663253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (3146040428965707642439737037067663253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3146040428965707642439737037067663253124999 rfl
  have hInt42 : (4 : Int) * 3146040428965707642439737037067663253125000 < (4424100370480413865417620602293064485396241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 688139395578411026493913658608540443688722 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G035082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G035082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G035082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4424100370480413865417620602293064485396241 : Int) - (Nat.log2 25168323431725661139517896296541306025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G035082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G035082E2LogDown_exact : rdn (q11EdgeS001G035082E2LogArgument / pow2z q11EdgeS001G035082E2LogK) = q11EdgeS001G035082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G035082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G035082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G035082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G035082E2LogArgument = N3.frac (4424100370480413865417620602293064485396241) (25168323431725661139517896296541306025000000) := rfl
  have hInt11 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6292080857931415284879474074135326506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4424100370480413865417620602293064485396241 : Int) * 4 * (6292080857931415284879474074135326506250000 : Int) = (4424100370480413865417620602293064485396241 : Int) * 25168323431725661139517896296541306025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G035082E2LogArgument / pow2z q11EdgeS001G035082E2LogK) = N3.frac (4424100370480413865417620602293064485396241) (6292080857931415284879474074135326506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6292080857931415284879474074135326506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (773090796132 : Int) * 6292080857931415284879474074135326506250000 ≤ (4424100370480413865417620602293064485396241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6209079050502028821307692310782148436590016 rfl
  have hInt19 : (4424100370480413865417620602293064485396241 : Int) * 1099511627776 < ((773090796132 : Int)+1) * 6292080857931415284879474074135326506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83001807429386463571781763353178069659983 rfl
  have hBridge20 : (rdn (q11EdgeS001G035082E2LogArgument / pow2z q11EdgeS001G035082E2LogK)) = N3.frac (773090796132) 1099511627776 := root129_rdn_cert (773090796132 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G035082E2LogDown = N3.frac (193272699033) (274877906944) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (773090796132 : Int) * 274877906944 = (193272699033 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G035082E2LogArgument / pow2z q11EdgeS001G035082E2LogK)) = q11EdgeS001G035082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G035082E2LogUp_exact : rup (q11EdgeS001G035082E2LogArgument / pow2z q11EdgeS001G035082E2LogK) = q11EdgeS001G035082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS001G035082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G035082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G035082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G035082E2LogArgument = N3.frac (4424100370480413865417620602293064485396241) (25168323431725661139517896296541306025000000) := rfl
  have hInt18 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6292080857931415284879474074135326506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4424100370480413865417620602293064485396241 : Int) * 4 * (6292080857931415284879474074135326506250000 : Int) = (4424100370480413865417620602293064485396241 : Int) * 25168323431725661139517896296541306025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G035082E2LogArgument / pow2z q11EdgeS001G035082E2LogK) = N3.frac (4424100370480413865417620602293064485396241) (6292080857931415284879474074135326506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6292080857931415284879474074135326506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((773090796133 : Int)-1) * 6292080857931415284879474074135326506250000 < (4424100370480413865417620602293064485396241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6209079050502028821307692310782148436590015 rfl
  have hInt26 : (4424100370480413865417620602293064485396241 : Int) * 1099511627776 ≤ (773090796133 : Int) * 6292080857931415284879474074135326506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83001807429386463571781763353178069659984 rfl
  have hBridge27 : (rup (q11EdgeS001G035082E2LogArgument / pow2z q11EdgeS001G035082E2LogK)) = N3.frac (773090796133) 1099511627776 := root129_rup_cert (773090796133 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G035082E2LogUp = N3.frac (773090796133) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (773090796133 : Int) * 1099511627776 = (773090796133 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G035082E2LogArgument / pow2z q11EdgeS001G035082E2LogK)) = q11EdgeS001G035082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G035082E2LogY_exact : logCoordinate q11EdgeS001G035082E2LogDown = q11EdgeS001G035082E2LogY := by
  have hBridge1 : q11EdgeS001G035082E2LogDown = N3.frac (193272699033) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((193272699033 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-81605207911 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G035082E2LogDown - (1 : Rat)) = N3.frac (-81605207911) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((193272699033 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (468150605977 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G035082E2LogDown + (1 : Rat)) = N3.frac (468150605977) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-81605207911 : Int) * 274877906944 * (468150605977 : Int) = (-81605207911 : Int) * 274877906944 * (468150605977 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G035082E2LogDown - (1 : Rat)) / (q11EdgeS001G035082E2LogDown + (1 : Rat))) = N3.frac (-81605207911) (468150605977) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G035082E2LogDown = ((q11EdgeS001G035082E2LogDown - (1 : Rat)) / (q11EdgeS001G035082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G035082E2LogDown = N3.frac (-81605207911) (468150605977) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G035082E2LogY = N3.frac (-81605207911) (468150605977) := rfl
  have hInt23 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-81605207911 : Int) * 468150605977 = (-81605207911 : Int) * 468150605977 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G035082E2LogDown = q11EdgeS001G035082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G035082E2LogH0 : Rat := ((1770177806358992277435800377694332679620340195324835265970711831385321551914259794113772800092520492550625542590852768172 : Rat) / 1752101000817475743587124199196735303529355390495392319439149984836396451328976856854071898077828742499813899882227593785)
def q11EdgeS001G035082E2LogH1 : Rat := ((2714475554889742160342304600845840051703787268197762708950957270686004811978550650225244238778147 : Rat) / 7994438353514998682504036161594193281218067434191970863498639064957312106523840809791322794958665)
def q11EdgeS001G035082E2LogH2 : Rat := ((7457533129284103597121743909302775966638179447448570763022879418232550752 : Rat) / 36476803881929580926278002505708251201750050663998653073634107010536535385)
def q11EdgeS001G035082E2LogH3 : Rat := ((4870472126394862804316535356742767576507645131535 : Rat) / 33287071901823669077239167484324099293290429985813)
def q11EdgeS001G035082E2LogH4 : Rat := ((2470749578266733222225108 : Rat) / 21697333997786598504328371)
def q11EdgeS001G035082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G035082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G035082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G035082E2LogP1 : Rat := ((6659409958197536983921 : Rat) / 219164989876632308124529)
def q11EdgeS001G035082E2LogP2 : Rat := ((44347740991340521279632607430652605412534241 : Rat) / 48033292787624342102798221478101153381371471841)
def q11EdgeS001G035082E2LogP3 : Rat := ((295329787981298178177635393657443299641691351369284411936278938961 : Rat) / 10527216127541004596328427851575252872077936699566710843761647044887889)
def q11EdgeS001G035082E2LogP4 : Rat := ((1966722131035024361103257470687010106292968099734379517719309123796490246880109997446081 : Rat) / 2307197216021644641415306251542335723295257556765359556565263799410479684422464880170655929281)
def q11EdgeS001G035082E2LogP5 : Rat := ((13097208944422122435078961128838065671901853272937822655683800679053232816501898841501975988454815853561463601 : Rat) / 505656854492777992377236421124598933197505163202133425523564209187993203846746567634652784438045813131259422765433649)
def q11EdgeS001G035082E2LogP6 : Rat := ((87219683669078533852324332439774021615793831472500246559565127439742821084303439203383327709112638086584607510453925483935963759521 : Rat) / 110822279395959424751792187308566413948504946590130728593359284956546903886836184763895961078658956337934787714810677052347308001288578876321)
theorem q11EdgeS001G035082E2LogH6_exact : hsum (q11EdgeS001G035082E2LogY ^ 2) 6 0 = q11EdgeS001G035082E2LogH6 := by
  have hBridge1 : q11EdgeS001G035082E2LogY = N3.frac (-81605207911) (468150605977) := rfl
  have hInt2 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-81605207911 : Int) * (-81605207911 : Int) * (219164989876632308124529 : Int) = (6659409958197536983921 : Int) * 468150605977 * 468150605977 := rfl
  have hBridge6 : (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogY) = N3.frac (6659409958197536983921) (219164989876632308124529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082E2LogY ^ 2) = (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogY) := pow_two q11EdgeS001G035082E2LogY
  have hBridge8 : (q11EdgeS001G035082E2LogY ^ 2) = N3.frac (6659409958197536983921) (219164989876632308124529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G035082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G035082E2LogH5_exact : hsum (q11EdgeS001G035082E2LogY ^ 2) 5 1 = q11EdgeS001G035082E2LogH5 := by
  have hBridge1 : q11EdgeS001G035082E2LogY = N3.frac (-81605207911) (468150605977) := rfl
  have hInt2 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-81605207911 : Int) * (-81605207911 : Int) * (219164989876632308124529 : Int) = (6659409958197536983921 : Int) * 468150605977 * 468150605977 := rfl
  have hBridge6 : (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogY) = N3.frac (6659409958197536983921) (219164989876632308124529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082E2LogY ^ 2) = (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogY) := pow_two q11EdgeS001G035082E2LogY
  have hBridge8 : (q11EdgeS001G035082E2LogY ^ 2) = N3.frac (6659409958197536983921) (219164989876632308124529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6659409958197536983921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 219164989876632308124529 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G035082E2LogY ^ 2) * q11EdgeS001G035082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G035082E2LogY ^ 2) * q11EdgeS001G035082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G035082E2LogY ^ 2) * q11EdgeS001G035082E2LogH6)) = q11EdgeS001G035082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082E2LogY ^ 2) 5 0 q11EdgeS001G035082E2LogH6 q11EdgeS001G035082E2LogH5 q11EdgeS001G035082E2LogH6_exact hBridge32
theorem q11EdgeS001G035082E2LogH4_exact : hsum (q11EdgeS001G035082E2LogY ^ 2) 4 2 = q11EdgeS001G035082E2LogH4 := by
  have hBridge1 : q11EdgeS001G035082E2LogY = N3.frac (-81605207911) (468150605977) := rfl
  have hInt2 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-81605207911 : Int) * (-81605207911 : Int) * (219164989876632308124529 : Int) = (6659409958197536983921 : Int) * 468150605977 * 468150605977 := rfl
  have hBridge6 : (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogY) = N3.frac (6659409958197536983921) (219164989876632308124529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082E2LogY ^ 2) = (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogY) := pow_two q11EdgeS001G035082E2LogY
  have hBridge8 : (q11EdgeS001G035082E2LogY ^ 2) = N3.frac (6659409958197536983921) (219164989876632308124529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082E2LogH4 = N3.frac (2470749578266733222225108) (21697333997786598504328371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2410814888642955389369819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6659409958197536983921 : Int) * (1 : Int) * (2410814888642955389369819 : Int) = (6659409958197536983921 : Int) * 219164989876632308124529 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G035082E2LogY ^ 2) * q11EdgeS001G035082E2LogH5) = N3.frac (6659409958197536983921) (2410814888642955389369819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2410814888642955389369819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21697333997786598504328371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2410814888642955389369819 + (6659409958197536983921 : Int) * 9) * (21697333997786598504328371 : Int) = (2470749578266733222225108 : Int) * 9 * 2410814888642955389369819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G035082E2LogY ^ 2) * q11EdgeS001G035082E2LogH5)) = N3.frac (2470749578266733222225108) (21697333997786598504328371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21697333997786598504328371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21697333997786598504328371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2470749578266733222225108 : Int) * 21697333997786598504328371 = (2470749578266733222225108 : Int) * 21697333997786598504328371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G035082E2LogY ^ 2) * q11EdgeS001G035082E2LogH5)) = q11EdgeS001G035082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082E2LogY ^ 2) 4 1 q11EdgeS001G035082E2LogH5 q11EdgeS001G035082E2LogH4 q11EdgeS001G035082E2LogH5_exact hBridge32
theorem q11EdgeS001G035082E2LogH3_exact : hsum (q11EdgeS001G035082E2LogY ^ 2) 3 3 = q11EdgeS001G035082E2LogH3 := by
  have hBridge1 : q11EdgeS001G035082E2LogY = N3.frac (-81605207911) (468150605977) := rfl
  have hInt2 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-81605207911 : Int) * (-81605207911 : Int) * (219164989876632308124529 : Int) = (6659409958197536983921 : Int) * 468150605977 * 468150605977 := rfl
  have hBridge6 : (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogY) = N3.frac (6659409958197536983921) (219164989876632308124529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082E2LogY ^ 2) = (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogY) := pow_two q11EdgeS001G035082E2LogY
  have hBridge8 : (q11EdgeS001G035082E2LogY ^ 2) = N3.frac (6659409958197536983921) (219164989876632308124529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082E2LogH3 = N3.frac (4870472126394862804316535356742767576507645131535) (33287071901823669077239167484324099293290429985813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082E2LogH4 = N3.frac (2470749578266733222225108) (21697333997786598504328371) := rfl
  have hInt19 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21697333997786598504328371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4755295985974809868177023926332014184755775712259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6659409958197536983921 : Int) * (2470749578266733222225108 : Int) * (4755295985974809868177023926332014184755775712259 : Int) = (16453734345721848019930204344393341678838488468 : Int) * 219164989876632308124529 * 21697333997786598504328371 := rfl
  have hBridge23 : ((q11EdgeS001G035082E2LogY ^ 2) * q11EdgeS001G035082E2LogH4) = N3.frac (16453734345721848019930204344393341678838488468) (4755295985974809868177023926332014184755775712259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4755295985974809868177023926332014184755775712259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33287071901823669077239167484324099293290429985813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4755295985974809868177023926332014184755775712259 + (16453734345721848019930204344393341678838488468 : Int) * 7) * (33287071901823669077239167484324099293290429985813 : Int) = (4870472126394862804316535356742767576507645131535 : Int) * 7 * 4755295985974809868177023926332014184755775712259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G035082E2LogY ^ 2) * q11EdgeS001G035082E2LogH4)) = N3.frac (4870472126394862804316535356742767576507645131535) (33287071901823669077239167484324099293290429985813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33287071901823669077239167484324099293290429985813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33287071901823669077239167484324099293290429985813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4870472126394862804316535356742767576507645131535 : Int) * 33287071901823669077239167484324099293290429985813 = (4870472126394862804316535356742767576507645131535 : Int) * 33287071901823669077239167484324099293290429985813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G035082E2LogY ^ 2) * q11EdgeS001G035082E2LogH4)) = q11EdgeS001G035082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082E2LogY ^ 2) 3 2 q11EdgeS001G035082E2LogH4 q11EdgeS001G035082E2LogH3 q11EdgeS001G035082E2LogH4_exact hBridge32
theorem q11EdgeS001G035082E2LogH2_exact : hsum (q11EdgeS001G035082E2LogY ^ 2) 2 4 = q11EdgeS001G035082E2LogH2 := by
  have hBridge1 : q11EdgeS001G035082E2LogY = N3.frac (-81605207911) (468150605977) := rfl
  have hInt2 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-81605207911 : Int) * (-81605207911 : Int) * (219164989876632308124529 : Int) = (6659409958197536983921 : Int) * 468150605977 * 468150605977 := rfl
  have hBridge6 : (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogY) = N3.frac (6659409958197536983921) (219164989876632308124529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082E2LogY ^ 2) = (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogY) := pow_two q11EdgeS001G035082E2LogY
  have hBridge8 : (q11EdgeS001G035082E2LogY ^ 2) = N3.frac (6659409958197536983921) (219164989876632308124529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082E2LogH2 = N3.frac (7457533129284103597121743909302775966638179447448570763022879418232550752) (36476803881929580926278002505708251201750050663998653073634107010536535385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082E2LogH3 = N3.frac (4870472126394862804316535356742767576507645131535) (33287071901823669077239167484324099293290429985813) := rfl
  have hInt19 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33287071901823669077239167484324099293290429985813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7295360776385916185255600501141650240350010132799730614726821402107307077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6659409958197536983921 : Int) * (4870472126394862804316535356742767576507645131535 : Int) * (7295360776385916185255600501141650240350010132799730614726821402107307077 : Int) = (32434470579637482373228681632225145257633862929768029659211603225048735 : Int) * 219164989876632308124529 * 33287071901823669077239167484324099293290429985813 := rfl
  have hBridge23 : ((q11EdgeS001G035082E2LogY ^ 2) * q11EdgeS001G035082E2LogH3) = N3.frac (32434470579637482373228681632225145257633862929768029659211603225048735) (7295360776385916185255600501141650240350010132799730614726821402107307077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7295360776385916185255600501141650240350010132799730614726821402107307077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36476803881929580926278002505708251201750050663998653073634107010536535385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7295360776385916185255600501141650240350010132799730614726821402107307077 + (32434470579637482373228681632225145257633862929768029659211603225048735 : Int) * 5) * (36476803881929580926278002505708251201750050663998653073634107010536535385 : Int) = (7457533129284103597121743909302775966638179447448570763022879418232550752 : Int) * 5 * 7295360776385916185255600501141650240350010132799730614726821402107307077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G035082E2LogY ^ 2) * q11EdgeS001G035082E2LogH3)) = N3.frac (7457533129284103597121743909302775966638179447448570763022879418232550752) (36476803881929580926278002505708251201750050663998653073634107010536535385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36476803881929580926278002505708251201750050663998653073634107010536535385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36476803881929580926278002505708251201750050663998653073634107010536535385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7457533129284103597121743909302775966638179447448570763022879418232550752 : Int) * 36476803881929580926278002505708251201750050663998653073634107010536535385 = (7457533129284103597121743909302775966638179447448570763022879418232550752 : Int) * 36476803881929580926278002505708251201750050663998653073634107010536535385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G035082E2LogY ^ 2) * q11EdgeS001G035082E2LogH3)) = q11EdgeS001G035082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082E2LogY ^ 2) 2 3 q11EdgeS001G035082E2LogH3 q11EdgeS001G035082E2LogH2 q11EdgeS001G035082E2LogH3_exact hBridge32
theorem q11EdgeS001G035082E2LogH1_exact : hsum (q11EdgeS001G035082E2LogY ^ 2) 1 5 = q11EdgeS001G035082E2LogH1 := by
  have hBridge1 : q11EdgeS001G035082E2LogY = N3.frac (-81605207911) (468150605977) := rfl
  have hInt2 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-81605207911 : Int) * (-81605207911 : Int) * (219164989876632308124529 : Int) = (6659409958197536983921 : Int) * 468150605977 * 468150605977 := rfl
  have hBridge6 : (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogY) = N3.frac (6659409958197536983921) (219164989876632308124529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082E2LogY ^ 2) = (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogY) := pow_two q11EdgeS001G035082E2LogY
  have hBridge8 : (q11EdgeS001G035082E2LogY ^ 2) = N3.frac (6659409958197536983921) (219164989876632308124529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082E2LogH1 = N3.frac (2714475554889742160342304600845840051703787268197762708950957270686004811978550650225244238778147) (7994438353514998682504036161594193281218067434191970863498639064957312106523840809791322794958665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082E2LogH2 = N3.frac (7457533129284103597121743909302775966638179447448570763022879418232550752) (36476803881929580926278002505708251201750050663998653073634107010536535385) := rfl
  have hInt19 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36476803881929580926278002505708251201750050663998653073634107010536535385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7994438353514998682504036161594193281218067434191970863498639064957312106523840809791322794958665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6659409958197536983921 : Int) * (7457533129284103597121743909302775966638179447448570763022879418232550752 : Int) * (7994438353514998682504036161594193281218067434191970863498639064957312106523840809791322794958665 : Int) = (49662770384742599507625880314442291297764790133772421118077582366900776470603713628136640458592 : Int) * 219164989876632308124529 * 36476803881929580926278002505708251201750050663998653073634107010536535385 := rfl
  have hBridge23 : ((q11EdgeS001G035082E2LogY ^ 2) * q11EdgeS001G035082E2LogH2) = N3.frac (49662770384742599507625880314442291297764790133772421118077582366900776470603713628136640458592) (7994438353514998682504036161594193281218067434191970863498639064957312106523840809791322794958665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7994438353514998682504036161594193281218067434191970863498639064957312106523840809791322794958665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7994438353514998682504036161594193281218067434191970863498639064957312106523840809791322794958665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7994438353514998682504036161594193281218067434191970863498639064957312106523840809791322794958665 + (49662770384742599507625880314442291297764790133772421118077582366900776470603713628136640458592 : Int) * 3) * (7994438353514998682504036161594193281218067434191970863498639064957312106523840809791322794958665 : Int) = (2714475554889742160342304600845840051703787268197762708950957270686004811978550650225244238778147 : Int) * 3 * 7994438353514998682504036161594193281218067434191970863498639064957312106523840809791322794958665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G035082E2LogY ^ 2) * q11EdgeS001G035082E2LogH2)) = N3.frac (2714475554889742160342304600845840051703787268197762708950957270686004811978550650225244238778147) (7994438353514998682504036161594193281218067434191970863498639064957312106523840809791322794958665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7994438353514998682504036161594193281218067434191970863498639064957312106523840809791322794958665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7994438353514998682504036161594193281218067434191970863498639064957312106523840809791322794958665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2714475554889742160342304600845840051703787268197762708950957270686004811978550650225244238778147 : Int) * 7994438353514998682504036161594193281218067434191970863498639064957312106523840809791322794958665 = (2714475554889742160342304600845840051703787268197762708950957270686004811978550650225244238778147 : Int) * 7994438353514998682504036161594193281218067434191970863498639064957312106523840809791322794958665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G035082E2LogY ^ 2) * q11EdgeS001G035082E2LogH2)) = q11EdgeS001G035082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082E2LogY ^ 2) 1 4 q11EdgeS001G035082E2LogH2 q11EdgeS001G035082E2LogH1 q11EdgeS001G035082E2LogH2_exact hBridge32
theorem q11EdgeS001G035082E2LogH0_exact : hsum (q11EdgeS001G035082E2LogY ^ 2) 0 6 = q11EdgeS001G035082E2LogH0 := by
  have hBridge1 : q11EdgeS001G035082E2LogY = N3.frac (-81605207911) (468150605977) := rfl
  have hInt2 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-81605207911 : Int) * (-81605207911 : Int) * (219164989876632308124529 : Int) = (6659409958197536983921 : Int) * 468150605977 * 468150605977 := rfl
  have hBridge6 : (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogY) = N3.frac (6659409958197536983921) (219164989876632308124529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082E2LogY ^ 2) = (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogY) := pow_two q11EdgeS001G035082E2LogY
  have hBridge8 : (q11EdgeS001G035082E2LogY ^ 2) = N3.frac (6659409958197536983921) (219164989876632308124529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082E2LogH0 = N3.frac (1770177806358992277435800377694332679620340195324835265970711831385321551914259794113772800092520492550625542590852768172) (1752101000817475743587124199196735303529355390495392319439149984836396451328976856854071898077828742499813899882227593785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082E2LogH1 = N3.frac (2714475554889742160342304600845840051703787268197762708950957270686004811978550650225244238778147) (7994438353514998682504036161594193281218067434191970863498639064957312106523840809791322794958665) := rfl
  have hInt19 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7994438353514998682504036161594193281218067434191970863498639064957312106523840809791322794958665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1752101000817475743587124199196735303529355390495392319439149984836396451328976856854071898077828742499813899882227593785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6659409958197536983921 : Int) * (2714475554889742160342304600845840051703787268197762708950957270686004811978550650225244238778147 : Int) * (1752101000817475743587124199196735303529355390495392319439149984836396451328976856854071898077828742499813899882227593785 : Int) = (18076805541516533848676178497597376090984804829442946531561846548925100585282937259700902014691750050811642708625174387 : Int) * 219164989876632308124529 * 7994438353514998682504036161594193281218067434191970863498639064957312106523840809791322794958665 := rfl
  have hBridge23 : ((q11EdgeS001G035082E2LogY ^ 2) * q11EdgeS001G035082E2LogH1) = N3.frac (18076805541516533848676178497597376090984804829442946531561846548925100585282937259700902014691750050811642708625174387) (1752101000817475743587124199196735303529355390495392319439149984836396451328976856854071898077828742499813899882227593785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1752101000817475743587124199196735303529355390495392319439149984836396451328976856854071898077828742499813899882227593785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1752101000817475743587124199196735303529355390495392319439149984836396451328976856854071898077828742499813899882227593785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1752101000817475743587124199196735303529355390495392319439149984836396451328976856854071898077828742499813899882227593785 + (18076805541516533848676178497597376090984804829442946531561846548925100585282937259700902014691750050811642708625174387 : Int) * 1) * (1752101000817475743587124199196735303529355390495392319439149984836396451328976856854071898077828742499813899882227593785 : Int) = (1770177806358992277435800377694332679620340195324835265970711831385321551914259794113772800092520492550625542590852768172 : Int) * 1 * 1752101000817475743587124199196735303529355390495392319439149984836396451328976856854071898077828742499813899882227593785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G035082E2LogY ^ 2) * q11EdgeS001G035082E2LogH1)) = N3.frac (1770177806358992277435800377694332679620340195324835265970711831385321551914259794113772800092520492550625542590852768172) (1752101000817475743587124199196735303529355390495392319439149984836396451328976856854071898077828742499813899882227593785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1752101000817475743587124199196735303529355390495392319439149984836396451328976856854071898077828742499813899882227593785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1752101000817475743587124199196735303529355390495392319439149984836396451328976856854071898077828742499813899882227593785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1770177806358992277435800377694332679620340195324835265970711831385321551914259794113772800092520492550625542590852768172 : Int) * 1752101000817475743587124199196735303529355390495392319439149984836396451328976856854071898077828742499813899882227593785 = (1770177806358992277435800377694332679620340195324835265970711831385321551914259794113772800092520492550625542590852768172 : Int) * 1752101000817475743587124199196735303529355390495392319439149984836396451328976856854071898077828742499813899882227593785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G035082E2LogY ^ 2) * q11EdgeS001G035082E2LogH1)) = q11EdgeS001G035082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082E2LogY ^ 2) 0 5 q11EdgeS001G035082E2LogH1 q11EdgeS001G035082E2LogH0 q11EdgeS001G035082E2LogH1_exact hBridge32
theorem q11EdgeS001G035082E2LogP0_exact : (q11EdgeS001G035082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G035082E2LogP0 := by
  have hBridge1 : q11EdgeS001G035082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G035082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G035082E2LogP1_exact : (q11EdgeS001G035082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G035082E2LogP1 := by
  have hBridge1 : q11EdgeS001G035082E2LogP1 = N3.frac (6659409958197536983921) (219164989876632308124529) := rfl
  have hBridge2 : q11EdgeS001G035082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G035082E2LogY = N3.frac (-81605207911) (468150605977) := rfl
  have hInt4 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-81605207911 : Int) * (-81605207911 : Int) * (219164989876632308124529 : Int) = (6659409958197536983921 : Int) * 468150605977 * 468150605977 := rfl
  have hBridge8 : (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogY) = N3.frac (6659409958197536983921) (219164989876632308124529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082E2LogY ^ 2) = (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogY) := pow_two q11EdgeS001G035082E2LogY
  have hBridge10 : (q11EdgeS001G035082E2LogY ^ 2) = N3.frac (6659409958197536983921) (219164989876632308124529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6659409958197536983921 : Int) * (219164989876632308124529 : Int) = (6659409958197536983921 : Int) * 1 * 219164989876632308124529 := rfl
  have hBridge15 : (q11EdgeS001G035082E2LogP0 * (q11EdgeS001G035082E2LogY ^ 2)) = N3.frac (6659409958197536983921) (219164989876632308124529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6659409958197536983921 : Int) * 219164989876632308124529 = (6659409958197536983921 : Int) * 219164989876632308124529 := rfl
  have hBridge19 : (q11EdgeS001G035082E2LogP0 * (q11EdgeS001G035082E2LogY ^ 2)) = q11EdgeS001G035082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082E2LogY ^ 2) 0 q11EdgeS001G035082E2LogP0 q11EdgeS001G035082E2LogP1 q11EdgeS001G035082E2LogP0_exact hBridge19
theorem q11EdgeS001G035082E2LogP2_exact : (q11EdgeS001G035082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G035082E2LogP2 := by
  have hBridge1 : q11EdgeS001G035082E2LogP2 = N3.frac (44347740991340521279632607430652605412534241) (48033292787624342102798221478101153381371471841) := rfl
  have hBridge2 : q11EdgeS001G035082E2LogP1 = N3.frac (6659409958197536983921) (219164989876632308124529) := rfl
  have hBridge3 : q11EdgeS001G035082E2LogY = N3.frac (-81605207911) (468150605977) := rfl
  have hInt4 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-81605207911 : Int) * (-81605207911 : Int) * (219164989876632308124529 : Int) = (6659409958197536983921 : Int) * 468150605977 * 468150605977 := rfl
  have hBridge8 : (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogY) = N3.frac (6659409958197536983921) (219164989876632308124529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082E2LogY ^ 2) = (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogY) := pow_two q11EdgeS001G035082E2LogY
  have hBridge10 : (q11EdgeS001G035082E2LogY ^ 2) = N3.frac (6659409958197536983921) (219164989876632308124529) := hBridge9.trans hBridge8
  have hInt11 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (48033292787624342102798221478101153381371471841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6659409958197536983921 : Int) * (6659409958197536983921 : Int) * (48033292787624342102798221478101153381371471841 : Int) = (44347740991340521279632607430652605412534241 : Int) * 219164989876632308124529 * 219164989876632308124529 := rfl
  have hBridge15 : (q11EdgeS001G035082E2LogP1 * (q11EdgeS001G035082E2LogY ^ 2)) = N3.frac (44347740991340521279632607430652605412534241) (48033292787624342102798221478101153381371471841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48033292787624342102798221478101153381371471841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (48033292787624342102798221478101153381371471841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44347740991340521279632607430652605412534241 : Int) * 48033292787624342102798221478101153381371471841 = (44347740991340521279632607430652605412534241 : Int) * 48033292787624342102798221478101153381371471841 := rfl
  have hBridge19 : (q11EdgeS001G035082E2LogP1 * (q11EdgeS001G035082E2LogY ^ 2)) = q11EdgeS001G035082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082E2LogY ^ 2) 1 q11EdgeS001G035082E2LogP1 q11EdgeS001G035082E2LogP2 q11EdgeS001G035082E2LogP1_exact hBridge19
theorem q11EdgeS001G035082E2LogP3_exact : (q11EdgeS001G035082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G035082E2LogP3 := by
  have hBridge1 : q11EdgeS001G035082E2LogP3 = N3.frac (295329787981298178177635393657443299641691351369284411936278938961) (10527216127541004596328427851575252872077936699566710843761647044887889) := rfl
  have hBridge2 : q11EdgeS001G035082E2LogP2 = N3.frac (44347740991340521279632607430652605412534241) (48033292787624342102798221478101153381371471841) := rfl
  have hBridge3 : q11EdgeS001G035082E2LogY = N3.frac (-81605207911) (468150605977) := rfl
  have hInt4 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-81605207911 : Int) * (-81605207911 : Int) * (219164989876632308124529 : Int) = (6659409958197536983921 : Int) * 468150605977 * 468150605977 := rfl
  have hBridge8 : (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogY) = N3.frac (6659409958197536983921) (219164989876632308124529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082E2LogY ^ 2) = (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogY) := pow_two q11EdgeS001G035082E2LogY
  have hBridge10 : (q11EdgeS001G035082E2LogY ^ 2) = N3.frac (6659409958197536983921) (219164989876632308124529) := hBridge9.trans hBridge8
  have hInt11 : (48033292787624342102798221478101153381371471841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10527216127541004596328427851575252872077936699566710843761647044887889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44347740991340521279632607430652605412534241 : Int) * (6659409958197536983921 : Int) * (10527216127541004596328427851575252872077936699566710843761647044887889 : Int) = (295329787981298178177635393657443299641691351369284411936278938961 : Int) * 48033292787624342102798221478101153381371471841 * 219164989876632308124529 := rfl
  have hBridge15 : (q11EdgeS001G035082E2LogP2 * (q11EdgeS001G035082E2LogY ^ 2)) = N3.frac (295329787981298178177635393657443299641691351369284411936278938961) (10527216127541004596328427851575252872077936699566710843761647044887889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10527216127541004596328427851575252872077936699566710843761647044887889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10527216127541004596328427851575252872077936699566710843761647044887889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (295329787981298178177635393657443299641691351369284411936278938961 : Int) * 10527216127541004596328427851575252872077936699566710843761647044887889 = (295329787981298178177635393657443299641691351369284411936278938961 : Int) * 10527216127541004596328427851575252872077936699566710843761647044887889 := rfl
  have hBridge19 : (q11EdgeS001G035082E2LogP2 * (q11EdgeS001G035082E2LogY ^ 2)) = q11EdgeS001G035082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082E2LogY ^ 2) 2 q11EdgeS001G035082E2LogP2 q11EdgeS001G035082E2LogP3 q11EdgeS001G035082E2LogP2_exact hBridge19
theorem q11EdgeS001G035082E2LogP4_exact : (q11EdgeS001G035082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G035082E2LogP4 := by
  have hBridge1 : q11EdgeS001G035082E2LogP4 = N3.frac (1966722131035024361103257470687010106292968099734379517719309123796490246880109997446081) (2307197216021644641415306251542335723295257556765359556565263799410479684422464880170655929281) := rfl
  have hBridge2 : q11EdgeS001G035082E2LogP3 = N3.frac (295329787981298178177635393657443299641691351369284411936278938961) (10527216127541004596328427851575252872077936699566710843761647044887889) := rfl
  have hBridge3 : q11EdgeS001G035082E2LogY = N3.frac (-81605207911) (468150605977) := rfl
  have hInt4 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-81605207911 : Int) * (-81605207911 : Int) * (219164989876632308124529 : Int) = (6659409958197536983921 : Int) * 468150605977 * 468150605977 := rfl
  have hBridge8 : (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogY) = N3.frac (6659409958197536983921) (219164989876632308124529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082E2LogY ^ 2) = (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogY) := pow_two q11EdgeS001G035082E2LogY
  have hBridge10 : (q11EdgeS001G035082E2LogY ^ 2) = N3.frac (6659409958197536983921) (219164989876632308124529) := hBridge9.trans hBridge8
  have hInt11 : (10527216127541004596328427851575252872077936699566710843761647044887889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2307197216021644641415306251542335723295257556765359556565263799410479684422464880170655929281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (295329787981298178177635393657443299641691351369284411936278938961 : Int) * (6659409958197536983921 : Int) * (2307197216021644641415306251542335723295257556765359556565263799410479684422464880170655929281 : Int) = (1966722131035024361103257470687010106292968099734379517719309123796490246880109997446081 : Int) * 10527216127541004596328427851575252872077936699566710843761647044887889 * 219164989876632308124529 := rfl
  have hBridge15 : (q11EdgeS001G035082E2LogP3 * (q11EdgeS001G035082E2LogY ^ 2)) = N3.frac (1966722131035024361103257470687010106292968099734379517719309123796490246880109997446081) (2307197216021644641415306251542335723295257556765359556565263799410479684422464880170655929281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2307197216021644641415306251542335723295257556765359556565263799410479684422464880170655929281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2307197216021644641415306251542335723295257556765359556565263799410479684422464880170655929281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1966722131035024361103257470687010106292968099734379517719309123796490246880109997446081 : Int) * 2307197216021644641415306251542335723295257556765359556565263799410479684422464880170655929281 = (1966722131035024361103257470687010106292968099734379517719309123796490246880109997446081 : Int) * 2307197216021644641415306251542335723295257556765359556565263799410479684422464880170655929281 := rfl
  have hBridge19 : (q11EdgeS001G035082E2LogP3 * (q11EdgeS001G035082E2LogY ^ 2)) = q11EdgeS001G035082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082E2LogY ^ 2) 3 q11EdgeS001G035082E2LogP3 q11EdgeS001G035082E2LogP4 q11EdgeS001G035082E2LogP3_exact hBridge19
theorem q11EdgeS001G035082E2LogP5_exact : (q11EdgeS001G035082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G035082E2LogP5 := by
  have hBridge1 : q11EdgeS001G035082E2LogP5 = N3.frac (13097208944422122435078961128838065671901853272937822655683800679053232816501898841501975988454815853561463601) (505656854492777992377236421124598933197505163202133425523564209187993203846746567634652784438045813131259422765433649) := rfl
  have hBridge2 : q11EdgeS001G035082E2LogP4 = N3.frac (1966722131035024361103257470687010106292968099734379517719309123796490246880109997446081) (2307197216021644641415306251542335723295257556765359556565263799410479684422464880170655929281) := rfl
  have hBridge3 : q11EdgeS001G035082E2LogY = N3.frac (-81605207911) (468150605977) := rfl
  have hInt4 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-81605207911 : Int) * (-81605207911 : Int) * (219164989876632308124529 : Int) = (6659409958197536983921 : Int) * 468150605977 * 468150605977 := rfl
  have hBridge8 : (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogY) = N3.frac (6659409958197536983921) (219164989876632308124529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082E2LogY ^ 2) = (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogY) := pow_two q11EdgeS001G035082E2LogY
  have hBridge10 : (q11EdgeS001G035082E2LogY ^ 2) = N3.frac (6659409958197536983921) (219164989876632308124529) := hBridge9.trans hBridge8
  have hInt11 : (2307197216021644641415306251542335723295257556765359556565263799410479684422464880170655929281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (505656854492777992377236421124598933197505163202133425523564209187993203846746567634652784438045813131259422765433649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1966722131035024361103257470687010106292968099734379517719309123796490246880109997446081 : Int) * (6659409958197536983921 : Int) * (505656854492777992377236421124598933197505163202133425523564209187993203846746567634652784438045813131259422765433649 : Int) = (13097208944422122435078961128838065671901853272937822655683800679053232816501898841501975988454815853561463601 : Int) * 2307197216021644641415306251542335723295257556765359556565263799410479684422464880170655929281 * 219164989876632308124529 := rfl
  have hBridge15 : (q11EdgeS001G035082E2LogP4 * (q11EdgeS001G035082E2LogY ^ 2)) = N3.frac (13097208944422122435078961128838065671901853272937822655683800679053232816501898841501975988454815853561463601) (505656854492777992377236421124598933197505163202133425523564209187993203846746567634652784438045813131259422765433649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (505656854492777992377236421124598933197505163202133425523564209187993203846746567634652784438045813131259422765433649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (505656854492777992377236421124598933197505163202133425523564209187993203846746567634652784438045813131259422765433649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13097208944422122435078961128838065671901853272937822655683800679053232816501898841501975988454815853561463601 : Int) * 505656854492777992377236421124598933197505163202133425523564209187993203846746567634652784438045813131259422765433649 = (13097208944422122435078961128838065671901853272937822655683800679053232816501898841501975988454815853561463601 : Int) * 505656854492777992377236421124598933197505163202133425523564209187993203846746567634652784438045813131259422765433649 := rfl
  have hBridge19 : (q11EdgeS001G035082E2LogP4 * (q11EdgeS001G035082E2LogY ^ 2)) = q11EdgeS001G035082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082E2LogY ^ 2) 4 q11EdgeS001G035082E2LogP4 q11EdgeS001G035082E2LogP5 q11EdgeS001G035082E2LogP4_exact hBridge19
theorem q11EdgeS001G035082E2LogP6_exact : (q11EdgeS001G035082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G035082E2LogP6 := by
  have hBridge1 : q11EdgeS001G035082E2LogP6 = N3.frac (87219683669078533852324332439774021615793831472500246559565127439742821084303439203383327709112638086584607510453925483935963759521) (110822279395959424751792187308566413948504946590130728593359284956546903886836184763895961078658956337934787714810677052347308001288578876321) := rfl
  have hBridge2 : q11EdgeS001G035082E2LogP5 = N3.frac (13097208944422122435078961128838065671901853272937822655683800679053232816501898841501975988454815853561463601) (505656854492777992377236421124598933197505163202133425523564209187993203846746567634652784438045813131259422765433649) := rfl
  have hBridge3 : q11EdgeS001G035082E2LogY = N3.frac (-81605207911) (468150605977) := rfl
  have hInt4 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-81605207911 : Int) * (-81605207911 : Int) * (219164989876632308124529 : Int) = (6659409958197536983921 : Int) * 468150605977 * 468150605977 := rfl
  have hBridge8 : (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogY) = N3.frac (6659409958197536983921) (219164989876632308124529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082E2LogY ^ 2) = (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogY) := pow_two q11EdgeS001G035082E2LogY
  have hBridge10 : (q11EdgeS001G035082E2LogY ^ 2) = N3.frac (6659409958197536983921) (219164989876632308124529) := hBridge9.trans hBridge8
  have hInt11 : (505656854492777992377236421124598933197505163202133425523564209187993203846746567634652784438045813131259422765433649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (110822279395959424751792187308566413948504946590130728593359284956546903886836184763895961078658956337934787714810677052347308001288578876321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13097208944422122435078961128838065671901853272937822655683800679053232816501898841501975988454815853561463601 : Int) * (6659409958197536983921 : Int) * (110822279395959424751792187308566413948504946590130728593359284956546903886836184763895961078658956337934787714810677052347308001288578876321 : Int) = (87219683669078533852324332439774021615793831472500246559565127439742821084303439203383327709112638086584607510453925483935963759521 : Int) * 505656854492777992377236421124598933197505163202133425523564209187993203846746567634652784438045813131259422765433649 * 219164989876632308124529 := rfl
  have hBridge15 : (q11EdgeS001G035082E2LogP5 * (q11EdgeS001G035082E2LogY ^ 2)) = N3.frac (87219683669078533852324332439774021615793831472500246559565127439742821084303439203383327709112638086584607510453925483935963759521) (110822279395959424751792187308566413948504946590130728593359284956546903886836184763895961078658956337934787714810677052347308001288578876321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (110822279395959424751792187308566413948504946590130728593359284956546903886836184763895961078658956337934787714810677052347308001288578876321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (110822279395959424751792187308566413948504946590130728593359284956546903886836184763895961078658956337934787714810677052347308001288578876321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87219683669078533852324332439774021615793831472500246559565127439742821084303439203383327709112638086584607510453925483935963759521 : Int) * 110822279395959424751792187308566413948504946590130728593359284956546903886836184763895961078658956337934787714810677052347308001288578876321 = (87219683669078533852324332439774021615793831472500246559565127439742821084303439203383327709112638086584607510453925483935963759521 : Int) * 110822279395959424751792187308566413948504946590130728593359284956546903886836184763895961078658956337934787714810677052347308001288578876321 := rfl
  have hBridge19 : (q11EdgeS001G035082E2LogP5 * (q11EdgeS001G035082E2LogY ^ 2)) = q11EdgeS001G035082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082E2LogY ^ 2) 5 q11EdgeS001G035082E2LogP5 q11EdgeS001G035082E2LogP6 q11EdgeS001G035082E2LogP5_exact hBridge19
def q11EdgeS001G035082E2LogPositive : QI := ⟨((-1911522125785 : Rat) / 1099511627776), ((-238940265645 : Rat) / 137438953472)⟩
theorem q11EdgeS001G035082E2LogPositive_exact : logPos q11EdgeS001G035082E2LogArgument q11EdgeS001G035082E2LogK = q11EdgeS001G035082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G035082E2LogArgument q11EdgeS001G035082E2LogK q11EdgeS001G035082E2LogDown q11EdgeS001G035082E2LogUp q11EdgeS001G035082E2LogY q11EdgeS001G035082E2LogH0 q11EdgeS001G035082E2LogP6 q11EdgeS001G035082E2LogPositive
    q11EdgeS001G035082E2LogDown_exact q11EdgeS001G035082E2LogUp_exact q11EdgeS001G035082E2LogY_exact q11EdgeS001G035082E2LogH0_exact q11EdgeS001G035082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082E2LogDown = N3.frac (193272699033) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G035082E2LogUp = N3.frac (773090796133) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G035082E2LogY = N3.frac (-81605207911) (468150605977) := rfl
  have hBridge7 : q11EdgeS001G035082E2LogH0 = N3.frac (1770177806358992277435800377694332679620340195324835265970711831385321551914259794113772800092520492550625542590852768172) (1752101000817475743587124199196735303529355390495392319439149984836396451328976856854071898077828742499813899882227593785) := rfl
  have hBridge8 : q11EdgeS001G035082E2LogP6 = N3.frac (87219683669078533852324332439774021615793831472500246559565127439742821084303439203383327709112638086584607510453925483935963759521) (110822279395959424751792187308566413948504946590130728593359284956546903886836184763895961078658956337934787714810677052347308001288578876321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (193272699033 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193272699032 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G035082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (468150605977 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 468150605976 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-81605207911 : Int) * 1 < (0 : Int) * 468150605977 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81605207910 rfl
  have hBridge16 : q11EdgeS001G035082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G035082E2LogY) = N3.frac (81605207911) (468150605977) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-81605207911) (468150605977))
  have hInt18 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1752101000817475743587124199196735303529355390495392319439149984836396451328976856854071898077828742499813899882227593785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (820247145265609441731810865548712488987336752868609380571789622178949359894672902515642544945062107309715771039592456963078349052945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-81605207911 : Int) * (1770177806358992277435800377694332679620340195324835265970711831385321551914259794113772800092520492550625542590852768172 : Int) * (820247145265609441731810865548712488987336752868609380571789622178949359894672902515642544945062107309715771039592456963078349052945 : Int) = (-144455727927363462704591883776438345126819614184033532061364922236866740397552350544322483340166774830621924096233725753465943408692 : Int) * 468150605977 * 1752101000817475743587124199196735303529355390495392319439149984836396451328976856854071898077828742499813899882227593785 := rfl
  have hBridge22 : (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogH0) = N3.frac (-144455727927363462704591883776438345126819614184033532061364922236866740397552350544322483340166774830621924096233725753465943408692) (820247145265609441731810865548712488987336752868609380571789622178949359894672902515642544945062107309715771039592456963078349052945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (820247145265609441731810865548712488987336752868609380571789622178949359894672902515642544945062107309715771039592456963078349052945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (820247145265609441731810865548712488987336752868609380571789622178949359894672902515642544945062107309715771039592456963078349052945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-144455727927363462704591883776438345126819614184033532061364922236866740397552350544322483340166774830621924096233725753465943408692 : Int) * (820247145265609441731810865548712488987336752868609380571789622178949359894672902515642544945062107309715771039592456963078349052945 : Int) = (-288911455854726925409183767552876690253639228368067064122729844473733480795104701088644966680333549661243848192467451506931886817384 : Int) * 1 * 820247145265609441731810865548712488987336752868609380571789622178949359894672902515642544945062107309715771039592456963078349052945 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogH0)) = N3.frac (-288911455854726925409183767552876690253639228368067064122729844473733480795104701088644966680333549661243848192467451506931886817384) (820247145265609441731810865548712488987336752868609380571789622178949359894672902515642544945062107309715771039592456963078349052945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (110822279395959424751792187308566413948504946590130728593359284956546903886836184763895961078658956337934787714810677052347308001288578876321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51881517254970806222855845305279655373142416019351720438629670070486853168045536530548628850356996972122555661397473519886040391067908897798837886370617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (81605207911 : Int) * (87219683669078533852324332439774021615793831472500246559565127439742821084303439203383327709112638086584607510453925483935963759521 : Int) * (51881517254970806222855845305279655373142416019351720438629670070486853168045536530548628850356996972122555661397473519886040391067908897798837886370617 : Int) = (7117580419746805076805978919352040919813463778624677899492074670465424038954256614804444672333184160373434115782924695102695613205872410770631 : Int) * 468150605977 * 110822279395959424751792187308566413948504946590130728593359284956546903886836184763895961078658956337934787714810677052347308001288578876321 := rfl
  have hBridge32 : ((-q11EdgeS001G035082E2LogY) * q11EdgeS001G035082E2LogP6) = N3.frac (7117580419746805076805978919352040919813463778624677899492074670465424038954256614804444672333184160373434115782924695102695613205872410770631) (51881517254970806222855845305279655373142416019351720438629670070486853168045536530548628850356996972122555661397473519886040391067908897798837886370617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (468150605977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-81605207911 : Int) * (-81605207911 : Int) * (219164989876632308124529 : Int) = (6659409958197536983921 : Int) * 468150605977 * 468150605977 := rfl
  have hBridge37 : (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogY) = N3.frac (6659409958197536983921) (219164989876632308124529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G035082E2LogY ^ 2) = (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogY) := pow_two q11EdgeS001G035082E2LogY
  have hBridge39 : (q11EdgeS001G035082E2LogY ^ 2) = N3.frac (6659409958197536983921) (219164989876632308124529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 219164989876632308124529 - (6659409958197536983921 : Int) * 1) * (219164989876632308124529 : Int) = (212505579918434771140608 : Int) * 1 * 219164989876632308124529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G035082E2LogY ^ 2)) = N3.frac (212505579918434771140608) (219164989876632308124529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (51881517254970806222855845305279655373142416019351720438629670070486853168045536530548628850356996972122555661397473519886040391067908897798837886370617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (219164989876632308124529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (50305078003206043966476849378303223167490657052618114145897777895694589848668085349349315586872611389958462717925411262745336642541822232703933175824384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (212505579918434771140608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (7117580419746805076805978919352040919813463778624677899492074670465424038954256614804444672333184160373434115782924695102695613205872410770631 : Int) * 219164989876632308124529 * (50305078003206043966476849378303223167490657052618114145897777895694589848668085349349315586872611389958462717925411262745336642541822232703933175824384 : Int) = (7117580419746805076805978919352040919813463778624677899492074670465424038954256614804444672333184160373434115782924695102695613205872410770631 : Int) * 51881517254970806222855845305279655373142416019351720438629670070486853168045536530548628850356996972122555661397473519886040391067908897798837886370617 * (212505579918434771140608 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G035082E2LogY) * q11EdgeS001G035082E2LogP6) / ((1 : Rat) - (q11EdgeS001G035082E2LogY ^ 2))) = N3.frac (7117580419746805076805978919352040919813463778624677899492074670465424038954256614804444672333184160373434115782924695102695613205872410770631) (50305078003206043966476849378303223167490657052618114145897777895694589848668085349349315586872611389958462717925411262745336642541822232703933175824384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (50305078003206043966476849378303223167490657052618114145897777895694589848668085349349315586872611389958462717925411262745336642541822232703933175824384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (25152539001603021983238424689151611583745328526309057072948888947847294924334042674674657793436305694979231358962705631372668321270911116351966587912192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (7117580419746805076805978919352040919813463778624677899492074670465424038954256614804444672333184160373434115782924695102695613205872410770631 : Int) * (25152539001603021983238424689151611583745328526309057072948888947847294924334042674674657793436305694979231358962705631372668321270911116351966587912192 : Int) = (7117580419746805076805978919352040919813463778624677899492074670465424038954256614804444672333184160373434115782924695102695613205872410770631 : Int) * 1 * 50305078003206043966476849378303223167490657052618114145897777895694589848668085349349315586872611389958462717925411262745336642541822232703933175824384 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G035082E2LogY) * q11EdgeS001G035082E2LogP6) / ((1 : Rat) - (q11EdgeS001G035082E2LogY ^ 2)))) = N3.frac (7117580419746805076805978919352040919813463778624677899492074670465424038954256614804444672333184160373434115782924695102695613205872410770631) (25152539001603021983238424689151611583745328526309057072948888947847294924334042674674657793436305694979231358962705631372668321270911116351966587912192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G035082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G035082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G035082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G035082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((773090796133 : Int) * 274877906944 - (193272699033 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G035082E2LogUp - q11EdgeS001G035082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (773090796132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (193272699033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (773090796132 : Int) = (1 : Int) * 1099511627776 * (193272699033 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G035082E2LogUp - q11EdgeS001G035082E2LogDown) / q11EdgeS001G035082E2LogDown) = N3.frac (1) (773090796132) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (820247145265609441731810865548712488987336752868609380571789622178949359894672902515642544945062107309715771039592456963078349052945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (25152539001603021983238424689151611583745328526309057072948888947847294924334042674674657793436305694979231358962705631372668321270911116351966587912192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (9683727515617163463546793505323370459741951482628986973085322244921208545868606429749743250472977692567004073200641668078477303689300779795507136346193920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-288911455854726925409183767552876690253639228368067064122729844473733480795104701088644966680333549661243848192467451506931886817384 : Int) * 25152539001603021983238424689151611583745328526309057072948888947847294924334042674674657793436305694979231358962705631372668321270911116351966587912192 - (7117580419746805076805978919352040919813463778624677899492074670465424038954256614804444672333184160373434115782924695102695613205872410770631 : Int) * 820247145265609441731810865548712488987336752868609380571789622178949359894672902515642544945062107309715771039592456963078349052945) * (9683727515617163463546793505323370459741951482628986973085322244921208545868606429749743250472977692567004073200641668078477303689300779795507136346193920 : Int) = (-3410849806711824684313875700779451470352274958232810158006996270918313080591239798959168257969220163732433856302569926893690778617855032670075967073511239 : Int) * 820247145265609441731810865548712488987336752868609380571789622178949359894672902515642544945062107309715771039592456963078349052945 * 25152539001603021983238424689151611583745328526309057072948888947847294924334042674674657793436305694979231358962705631372668321270911116351966587912192 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082E2LogY) * q11EdgeS001G035082E2LogP6) / ((1 : Rat) - (q11EdgeS001G035082E2LogY ^ 2))))) = N3.frac (-3410849806711824684313875700779451470352274958232810158006996270918313080591239798959168257969220163732433856302569926893690778617855032670075967073511239) (9683727515617163463546793505323370459741951482628986973085322244921208545868606429749743250472977692567004073200641668078477303689300779795507136346193920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G035082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (9683727515617163463546793505323370459741951482628986973085322244921208545868606429749743250472977692567004073200641668078477303689300779795507136346193920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (923512221872059198717765188724839254354663036597155282314808105938073019587383883452390980765626687294674308128418127830360155457429960231352532992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3410849806711824684313875700779451470352274958232810158006996270918313080591239798959168257969220163732433856302569926893690778617855032670075967073511239 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 9683727515617163463546793505323370459741951482628986973085322244921208545868606429749743250472977692567004073200641668078477303689300779795507136346193920) * (923512221872059198717765188724839254354663036597155282314808105938073019587383883452390980765626687294674308128418127830360155457429960231352532992000000000000000000000 : Int) = (-1605543771384565917313629835028482210254978595585699905591994688350241388054464262969472778635534763405626550951207367769534601494506182735956308335048554441212133121687 : Int) * 9683727515617163463546793505323370459741951482628986973085322244921208545868606429749743250472977692567004073200641668078477303689300779795507136346193920 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082E2LogY) * q11EdgeS001G035082E2LogP6) / ((1 : Rat) - (q11EdgeS001G035082E2LogY ^ 2))))) + ((q11EdgeS001G035082E2LogK : Rat) * L2.hi)) = N3.frac (-1605543771384565917313629835028482210254978595585699905591994688350241388054464262969472778635534763405626550951207367769534601494506182735956308335048554441212133121687) (923512221872059198717765188724839254354663036597155282314808105938073019587383883452390980765626687294674308128418127830360155457429960231352532992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (820247145265609441731810865548712488987336752868609380571789622178949359894672902515642544945062107309715771039592456963078349052945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (25152539001603021983238424689151611583745328526309057072948888947847294924334042674674657793436305694979231358962705631372668321270911116351966587912192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3227909171872387821182264501774456819913983827542995657695107414973736181956202143249914416824325897522334691066880556026159101229766926598502378782064640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-288911455854726925409183767552876690253639228368067064122729844473733480795104701088644966680333549661243848192467451506931886817384 : Int) * 25152539001603021983238424689151611583745328526309057072948888947847294924334042674674657793436305694979231358962705631372668321270911116351966587912192 + (7117580419746805076805978919352040919813463778624677899492074670465424038954256614804444672333184160373434115782924695102695613205872410770631 : Int) * 820247145265609441731810865548712488987336752868609380571789622178949359894672902515642544945062107309715771039592456963078349052945) * (3227909171872387821182264501774456819913983827542995657695107414973736181956202143249914416824325897522334691066880556026159101229766926598502378782064640 : Int) = (-1136949933743762587036278597212949234150401149992147682821998096103138528110954429654796888189932588678627350938341885913612921129593136833851403593375123 : Int) * 820247145265609441731810865548712488987336752868609380571789622178949359894672902515642544945062107309715771039592456963078349052945 * 25152539001603021983238424689151611583745328526309057072948888947847294924334042674674657793436305694979231358962705631372668321270911116351966587912192 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082E2LogY) * q11EdgeS001G035082E2LogP6) / ((1 : Rat) - (q11EdgeS001G035082E2LogY ^ 2))))) = N3.frac (-1136949933743762587036278597212949234150401149992147682821998096103138528110954429654796888189932588678627350938341885913612921129593136833851403593375123) (3227909171872387821182264501774456819913983827542995657695107414973736181956202143249914416824325897522334691066880556026159101229766926598502378782064640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3227909171872387821182264501774456819913983827542995657695107414973736181956202143249914416824325897522334691066880556026159101229766926598502378782064640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (773090796132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (9683727515617163463546793505323370459741951482628986973085322244921208545868606429749743250472977692567004073200641668078477303689300779795507136346193920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1136949933743762587036278597212949234150401149992147682821998096103138528110954429654796888189932588678627350938341885913612921129593136833851403593375123 : Int) * 773090796132 + (1 : Int) * 3227909171872387821182264501774456819913983827542995657695107414973736181956202143249914416824325897522334691066880556026159101229766926598502378782064640) * (9683727515617163463546793505323370459741951482628986973085322244921208545868606429749743250472977692567004073200641668078477303689300779795507136346193920 : Int) = (-3410849801218761771193980133733969674823153056251616838646582691955443480484149391149678649917630367426227823952504513635343746415180445208512179322394809 : Int) * 3227909171872387821182264501774456819913983827542995657695107414973736181956202143249914416824325897522334691066880556026159101229766926598502378782064640 * 773090796132 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082E2LogY) * q11EdgeS001G035082E2LogP6) / ((1 : Rat) - (q11EdgeS001G035082E2LogY ^ 2))))) + ((q11EdgeS001G035082E2LogUp - q11EdgeS001G035082E2LogDown) / q11EdgeS001G035082E2LogDown)) = N3.frac (-3410849801218761771193980133733969674823153056251616838646582691955443480484149391149678649917630367426227823952504513635343746415180445208512179322394809) (9683727515617163463546793505323370459741951482628986973085322244921208545868606429749743250472977692567004073200641668078477303689300779795507136346193920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G035082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (9683727515617163463546793505323370459741951482628986973085322244921208545868606429749743250472977692567004073200641668078477303689300779795507136346193920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (923512221872059198717765188724839254354663036597155282314808105938073019587383883452390980765626687294674308128418127830360155457429960231352532992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3410849801218761771193980133733969674823153056251616838646582691955443480484149391149678649917630367426227823952504513635343746415180445208512179322394809 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 9683727515617163463546793505323370459741951482628986973085322244921208545868606429749743250472977692567004073200641668078477303689300779795507136346193920) * (923512221872059198717765188724839254354663036597155282314808105938073019587383883452390980765626687294674308128418127830360155457429960231352532992000000000000000000000 : Int) = (-1605543770860706615447168746649889135222151648469626291444818185938577610316535772111458478752328681141135897069084243776282701741977432240263030751116151681699135086953 : Int) * 9683727515617163463546793505323370459741951482628986973085322244921208545868606429749743250472977692567004073200641668078477303689300779795507136346193920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082E2LogY) * q11EdgeS001G035082E2LogP6) / ((1 : Rat) - (q11EdgeS001G035082E2LogY ^ 2))))) + ((q11EdgeS001G035082E2LogUp - q11EdgeS001G035082E2LogDown) / q11EdgeS001G035082E2LogDown)) + ((q11EdgeS001G035082E2LogK : Rat) * L2.lo)) = N3.frac (-1605543770860706615447168746649889135222151648469626291444818185938577610316535772111458478752328681141135897069084243776282701741977432240263030751116151681699135086953) (923512221872059198717765188724839254354663036597155282314808105938073019587383883452390980765626687294674308128418127830360155457429960231352532992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (923512221872059198717765188724839254354663036597155282314808105938073019587383883452390980765626687294674308128418127830360155457429960231352532992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1911522125785 : Int) * 923512221872059198717765188724839254354663036597155282314808105938073019587383883452390980765626687294674308128418127830360155457429960231352532992000000000000000000000 ≤ (-1605543771384565917313629835028482210254978595585699905591994688350241388054464262969472778635534763405626550951207367769534601494506182735956308335048554441212133121687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 645090799666498772491626596330010403086206628440201544375087385940300942577958159993228206887797789331310390814646110969611352875574489127193913067093412852722342821888 rfl
  have hInt115 : (-1605543771384565917313629835028482210254978595585699905591994688350241388054464262969472778635534763405626550951207367769534601494506182735956308335048554441212133121687 : Int) * 1099511627776 < ((-1911522125785 : Int)+1) * 923512221872059198717765188724839254354663036597155282314808105938073019587383883452390980765626687294674308128418127830360155457429960231352532992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278421422205560426226138592394828851268456408156953737939720719997772077009425723459162773877828897963363917313772016860748802581855471104158619924906587147277657178111 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082E2LogY) * q11EdgeS001G035082E2LogP6) / ((1 : Rat) - (q11EdgeS001G035082E2LogY ^ 2))))) + ((q11EdgeS001G035082E2LogK : Rat) * L2.hi))) = N3.frac (-1911522125785) 1099511627776 := root129_rdn_cert (-1911522125785 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (923512221872059198717765188724839254354663036597155282314808105938073019587383883452390980765626687294674308128418127830360155457429960231352532992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1911522125160 : Int)-1) * 923512221872059198717765188724839254354663036597155282314808105938073019587383883452390980765626687294674308128418127830360155457429960231352532992000000000000000000000 < (-1605543770860706615447168746649889135222151648469626291444818185938577610316535772111458478752328681141135897069084243776282701741977432240263030751116151681699135086953 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 362858072293145036317617314095176944287240096620683580961659189629962837632852645370182405430627930926351807352411881332132377198361818693341947322064151052991669993471 rfl
  have hInt119 : (-1605543770860706615447168746649889135222151648469626291444818185938577610316535772111458478752328681141135897069084243776282701741977432240263030751116151681699135086953 : Int) * 1099511627776 ≤ (-1911522125160 : Int) * 923512221872059198717765188724839254354663036597155282314808105938073019587383883452390980765626687294674308128418127830360155457429960231352532992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 560654149578914162400147874629662310067422939976471701353148916308110181954531238082208575334998756368322500776006246498227778259068141538010585669935848947008330006528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082E2LogY) * q11EdgeS001G035082E2LogP6) / ((1 : Rat) - (q11EdgeS001G035082E2LogY ^ 2))))) + ((q11EdgeS001G035082E2LogUp - q11EdgeS001G035082E2LogDown) / q11EdgeS001G035082E2LogDown)) + ((q11EdgeS001G035082E2LogK : Rat) * L2.lo))) = N3.frac (-1911522125160) 1099511627776 := root129_rup_cert (-1911522125160 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G035082E2LogPositive.lo = N3.frac (-1911522125785) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G035082E2LogPositive.hi = N3.frac (-238940265645) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1911522125785 : Int) * 1099511627776 = (-1911522125785 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082E2LogY) * q11EdgeS001G035082E2LogP6) / ((1 : Rat) - (q11EdgeS001G035082E2LogY ^ 2))))) + ((q11EdgeS001G035082E2LogK : Rat) * L2.hi))) = q11EdgeS001G035082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1911522125160 : Int) * 137438953472 = (-238940265645 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G035082E2LogY * q11EdgeS001G035082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082E2LogY) * q11EdgeS001G035082E2LogP6) / ((1 : Rat) - (q11EdgeS001G035082E2LogY ^ 2))))) + ((q11EdgeS001G035082E2LogUp - q11EdgeS001G035082E2LogDown) / q11EdgeS001G035082E2LogDown)) + ((q11EdgeS001G035082E2LogK : Rat) * L2.lo))) = q11EdgeS001G035082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G035082E2LogValue : QI := ⟨((-1911522125785 : Rat) / 1099511627776), ((-238940265645 : Rat) / 137438953472)⟩
theorem q11EdgeS001G035082E2LogValue_exact : logI q11EdgeS001G035082E2LogArgument = q11EdgeS001G035082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G035082E2LogArgument q11EdgeS001G035082E2LogK q11EdgeS001G035082E2LogPositive q11EdgeS001G035082E2LogValue q11EdgeS001G035082E2LogK_exact q11EdgeS001G035082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082E2LogArgument = N3.frac (4424100370480413865417620602293064485396241) (25168323431725661139517896296541306025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25168323431725661139517896296541306025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25168323431725661139517896296541306024999999 rfl
  have hInt7 : (0 : Int) * 25168323431725661139517896296541306025000000 < (4424100370480413865417620602293064485396241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4424100370480413865417620602293064485396240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G035082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G035082E2LogPositive.lo = N3.frac (-1911522125785) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G035082E2LogPositive.hi = N3.frac (-238940265645) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G035082E2LogValue.lo = N3.frac (-1911522125785) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G035082E2LogValue.hi = N3.frac (-238940265645) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1911522125785 : Int) * 1099511627776 = (-1911522125785 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G035082E2LogPositive.lo = q11EdgeS001G035082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-238940265645 : Int) * 137438953472 = (-238940265645 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G035082E2LogPositive.hi = q11EdgeS001G035082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G035082E2AtanMagnitude : Rat := ((1995867812618773236329 : Rat) / 663786144050000000000)
def q11EdgeS001G035082E2AtanReduced : Rat := ((663786144050000000000 : Rat) / 1995867812618773236329)
def q11EdgeS001G035082E2AtanRatio : Rat := ((659276763581226763671 : Rat) / 8647257394525092945316)
def q11EdgeS001G035082E2AtanDown : Rat := ((2619625631 : Rat) / 34359738368)
def q11EdgeS001G035082E2AtanUp : Rat := ((83828020193 : Rat) / 1099511627776)
def q11EdgeS001G035082E2AtanIndex : Nat := 1
theorem q11EdgeS001G035082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G035082E2AtanArgument = q11EdgeS001G035082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G035082E2AtanArgument = N3.frac (1995867812618773236329) (663786144050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt5 : (0 : Int) * 663786144050000000000 ≤ (1995867812618773236329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1995867812618773236329 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G035082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G035082E2AtanMagnitude = N3.frac (1995867812618773236329) (663786144050000000000) := rfl
  have hInt8 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1995867812618773236329 : Int) * 663786144050000000000 = (1995867812618773236329 : Int) * 663786144050000000000 := rfl
  have hBridge11 : q11EdgeS001G035082E2AtanArgument = q11EdgeS001G035082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G035082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G035082E2AtanMagnitude = q11EdgeS001G035082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G035082E2AtanMagnitude = N3.frac (1995867812618773236329) (663786144050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt5 : (1 : Int) * 663786144050000000000 < (1995867812618773236329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1332081668568773236328 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G035082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1995867812618773236329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1995867812618773236329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 663786144050000000000 * (1995867812618773236329 : Int) = (663786144050000000000 : Int) * 1 * (1995867812618773236329 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G035082E2AtanMagnitude) = N3.frac (663786144050000000000) (1995867812618773236329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G035082E2AtanReduced = N3.frac (663786144050000000000) (1995867812618773236329) := rfl
  have hInt14 : (1995867812618773236329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1995867812618773236329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (663786144050000000000 : Int) * 1995867812618773236329 = (663786144050000000000 : Int) * 1995867812618773236329 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G035082E2AtanMagnitude) = q11EdgeS001G035082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G035082E2AtanIndex_exact : atIdx q11EdgeS001G035082E2AtanReduced = q11EdgeS001G035082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G035082E2AtanReduced = N3.frac (663786144050000000000) (1995867812618773236329) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1995867812618773236329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1995867812618773236328 rfl
  have hInt12 : (1 : Int) * 1995867812618773236329 ≤ (663786144050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3314421339781226763671 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G035082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1995867812618773236329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1995867812618773236328 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (663786144050000000000 : Int) * 8 < (3 : Int) * 1995867812618773236329 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 677314285456319708986 rfl
  have hBridge25 : q11EdgeS001G035082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G035082E2AtanIndex]
theorem q11EdgeS001G035082E2AtanRatio_exact : (q11EdgeS001G035082E2AtanReduced - (q11EdgeS001G035082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G035082E2AtanReduced * ((q11EdgeS001G035082E2AtanIndex : Rat) / 4)) = q11EdgeS001G035082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G035082E2AtanReduced = N3.frac (663786144050000000000) (1995867812618773236329) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G035082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G035082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G035082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G035082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1995867812618773236329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7983471250475092945316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((663786144050000000000 : Int) * 4 - (1 : Int) * 1995867812618773236329) * (7983471250475092945316 : Int) = (659276763581226763671 : Int) * 1995867812618773236329 * 4 := rfl
  have hBridge16 : (q11EdgeS001G035082E2AtanReduced - ((q11EdgeS001G035082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (659276763581226763671) (7983471250475092945316) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1995867812618773236329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1995867812618773236329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (663786144050000000000 : Int) * (1 : Int) * (1995867812618773236329 : Int) = (165946536012500000000 : Int) * 1995867812618773236329 * 4 := rfl
  have hBridge22 : (q11EdgeS001G035082E2AtanReduced * ((q11EdgeS001G035082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (165946536012500000000) (1995867812618773236329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1995867812618773236329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1995867812618773236329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1995867812618773236329 + (165946536012500000000 : Int) * 1) * (1995867812618773236329 : Int) = (2161814348631273236329 : Int) * 1 * 1995867812618773236329 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G035082E2AtanReduced * ((q11EdgeS001G035082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2161814348631273236329) (1995867812618773236329) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7983471250475092945316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1995867812618773236329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8647257394525092945316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2161814348631273236329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (659276763581226763671 : Int) * 1995867812618773236329 * (8647257394525092945316 : Int) = (659276763581226763671 : Int) * 7983471250475092945316 * (2161814348631273236329 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G035082E2AtanReduced - ((q11EdgeS001G035082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G035082E2AtanReduced * ((q11EdgeS001G035082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (659276763581226763671) (8647257394525092945316) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G035082E2AtanRatio = N3.frac (659276763581226763671) (8647257394525092945316) := rfl
  have hInt35 : (8647257394525092945316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8647257394525092945316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (659276763581226763671 : Int) * 8647257394525092945316 = (659276763581226763671 : Int) * 8647257394525092945316 := rfl
  have hBridge38 : ((q11EdgeS001G035082E2AtanReduced - ((q11EdgeS001G035082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G035082E2AtanReduced * ((q11EdgeS001G035082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G035082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G035082E2AtanDown_exact : rdn q11EdgeS001G035082E2AtanRatio = q11EdgeS001G035082E2AtanDown := by
  have hBridge1 : q11EdgeS001G035082E2AtanRatio = N3.frac (659276763581226763671) (8647257394525092945316) := rfl
  have hInt2 : 0 < (8647257394525092945316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (83828020192 : Int) * 8647257394525092945316 ≤ (659276763581226763671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6416952448251271505024 rfl
  have hInt4 : (659276763581226763671 : Int) * 1099511627776 < ((83828020192 : Int)+1) * 8647257394525092945316 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2230304946273821440291 rfl
  have hBridge5 : (rdn q11EdgeS001G035082E2AtanRatio) = N3.frac (83828020192) 1099511627776 := root129_rdn_cert (83828020192 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G035082E2AtanDown = N3.frac (2619625631) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83828020192 : Int) * 34359738368 = (2619625631 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G035082E2AtanRatio) = q11EdgeS001G035082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G035082E2AtanUp_exact : rup q11EdgeS001G035082E2AtanRatio = q11EdgeS001G035082E2AtanUp := by
  have hBridge1 : q11EdgeS001G035082E2AtanRatio = N3.frac (659276763581226763671) (8647257394525092945316) := rfl
  have hInt2 : 0 < (8647257394525092945316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((83828020193 : Int)-1) * 8647257394525092945316 < (659276763581226763671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6416952448251271505023 rfl
  have hInt4 : (659276763581226763671 : Int) * 1099511627776 ≤ (83828020193 : Int) * 8647257394525092945316 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2230304946273821440292 rfl
  have hBridge5 : (rup q11EdgeS001G035082E2AtanRatio) = N3.frac (83828020193) 1099511627776 := root129_rup_cert (83828020193 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G035082E2AtanUp = N3.frac (83828020193) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83828020193 : Int) * 1099511627776 = (83828020193 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G035082E2AtanRatio) = q11EdgeS001G035082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G035082E2AtanH0 : Rat := ((1133089766359218512506619307962250485725553469900022513127346317893128821142608966453985508240227584081048851 : Rat) / (495 * 2 ^ 350))
def q11EdgeS001G035082E2AtanH1 : Rat := ((319427062687235590978903323034723534511743911702271016995685478117934818469783429631789 : Rat) / (495 * 2 ^ 280))
def q11EdgeS001G035082E2AtanH2 : Rat := ((162231623449033201765567006370152675655614259356418649596188908691 : Rat) / (495 * 2 ^ 210))
def q11EdgeS001G035082E2AtanH3 : Rat := ((137364994004542877658527517171101051721763519 : Rat) / (693 * 2 ^ 140))
def q11EdgeS001G035082E2AtanH4 : Rat := ((12924745881872195004215 : Rat) / (99 * 2 ^ 70))
def q11EdgeS001G035082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G035082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G035082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G035082E2AtanP1 : Rat := ((6862438446592148161 : Rat) / (1 * 2 ^ 70))
def q11EdgeS001G035082E2AtanP2 : Rat := ((47093061433266055527899835056575681921 : Rat) / (1 * 2 ^ 140))
def q11EdgeS001G035082E2AtanP3 : Rat := ((323173235347370912524999172733873316244292155772841097281 : Rat) / (1 * 2 ^ 210))
def q11EdgeS001G035082E2AtanP4 : Rat := ((2217756435157370752129023141123697298549231244452794615417573854826166250241 : Rat) / (1 * 2 ^ 280))
def q11EdgeS001G035082E2AtanP5 : Rat := ((15219217025801087504310497592539331870973425344533877250349806948233724527658490485246473956801 : Rat) / (1 * 2 ^ 350))
def q11EdgeS001G035082E2AtanP6 : Rat := ((104440940044887188211878552917909894520938238216205678289881808966231417783478437641514167443963622756500105592961 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS001G035082E2AtanH6_exact : hsum (-q11EdgeS001G035082E2AtanDown ^ 2) 6 0 = q11EdgeS001G035082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G035082E2AtanDown = N3.frac (2619625631) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2619625631 : Int) * (2619625631 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6862438446592148161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanDown) = N3.frac (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082E2AtanDown ^ 2) = (q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanDown) := pow_two q11EdgeS001G035082E2AtanDown
  have hBridge8 : (q11EdgeS001G035082E2AtanDown ^ 2) = N3.frac (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082E2AtanDown ^ 2)) = N3.frac (-6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G035082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G035082E2AtanH5_exact : hsum (-q11EdgeS001G035082E2AtanDown ^ 2) 5 1 = q11EdgeS001G035082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G035082E2AtanDown = N3.frac (2619625631) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2619625631 : Int) * (2619625631 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6862438446592148161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanDown) = N3.frac (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082E2AtanDown ^ 2) = (q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanDown) := pow_two q11EdgeS001G035082E2AtanDown
  have hBridge8 : (q11EdgeS001G035082E2AtanDown ^ 2) = N3.frac (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082E2AtanDown ^ 2)) = N3.frac (-6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6862438446592148161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G035082E2AtanDown ^ 2)) * q11EdgeS001G035082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G035082E2AtanDown ^ 2)) * q11EdgeS001G035082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G035082E2AtanDown ^ 2)) * q11EdgeS001G035082E2AtanH6)) = q11EdgeS001G035082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082E2AtanDown ^ 2) 5 0 q11EdgeS001G035082E2AtanH6 q11EdgeS001G035082E2AtanH5 q11EdgeS001G035082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_574d1c2e7f8e6d37 : q11EdgeS001G035082E2AtanH4 = N3.frac (12924745881872195004215) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS001G035082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082E2AtanH4_exact : hsum (-q11EdgeS001G035082E2AtanDown ^ 2) 4 2 = q11EdgeS001G035082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G035082E2AtanDown = N3.frac (2619625631) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2619625631 : Int) * (2619625631 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6862438446592148161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanDown) = N3.frac (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082E2AtanDown ^ 2) = (q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanDown) := pow_two q11EdgeS001G035082E2AtanDown
  have hBridge8 : (q11EdgeS001G035082E2AtanDown ^ 2) = N3.frac (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082E2AtanDown ^ 2)) = N3.frac (-6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082E2AtanH4 = N3.frac (12924745881872195004215) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_574d1c2e7f8e6d37
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6862438446592148161 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-6862438446592148161 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G035082E2AtanDown ^ 2)) * q11EdgeS001G035082E2AtanH5) = N3.frac (-6862438446592148161) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-6862438446592148161 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12924745881872195004215 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G035082E2AtanDown ^ 2)) * q11EdgeS001G035082E2AtanH5)) = N3.frac (12924745881872195004215) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12924745881872195004215 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12924745881872195004215 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G035082E2AtanDown ^ 2)) * q11EdgeS001G035082E2AtanH5)) = q11EdgeS001G035082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082E2AtanDown ^ 2) 4 1 q11EdgeS001G035082E2AtanH5 q11EdgeS001G035082E2AtanH4 q11EdgeS001G035082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f7b82aad01997765 : q11EdgeS001G035082E2AtanH3 = N3.frac (137364994004542877658527517171101051721763519) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS001G035082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082E2AtanH3_exact : hsum (-q11EdgeS001G035082E2AtanDown ^ 2) 3 3 = q11EdgeS001G035082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G035082E2AtanDown = N3.frac (2619625631) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2619625631 : Int) * (2619625631 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6862438446592148161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanDown) = N3.frac (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082E2AtanDown ^ 2) = (q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanDown) := pow_two q11EdgeS001G035082E2AtanDown
  have hBridge8 : (q11EdgeS001G035082E2AtanDown ^ 2) = N3.frac (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082E2AtanDown ^ 2)) = N3.frac (-6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082E2AtanH3 = N3.frac (137364994004542877658527517171101051721763519) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_f7b82aad01997765
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082E2AtanH4 = N3.frac (12924745881872195004215) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_574d1c2e7f8e6d37
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6862438446592148161 : Int) * (12924745881872195004215 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-88695273052193289960677091558669299498615 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082E2AtanDown ^ 2)) * q11EdgeS001G035082E2AtanH4) = N3.frac (-88695273052193289960677091558669299498615) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-88695273052193289960677091558669299498615 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137364994004542877658527517171101051721763519 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G035082E2AtanDown ^ 2)) * q11EdgeS001G035082E2AtanH4)) = N3.frac (137364994004542877658527517171101051721763519) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137364994004542877658527517171101051721763519 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137364994004542877658527517171101051721763519 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G035082E2AtanDown ^ 2)) * q11EdgeS001G035082E2AtanH4)) = q11EdgeS001G035082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082E2AtanDown ^ 2) 3 2 q11EdgeS001G035082E2AtanH4 q11EdgeS001G035082E2AtanH3 q11EdgeS001G035082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4ca1c8a2c253b158 : q11EdgeS001G035082E2AtanH2 = N3.frac (162231623449033201765567006370152675655614259356418649596188908691) (((495 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS001G035082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082E2AtanH2_exact : hsum (-q11EdgeS001G035082E2AtanDown ^ 2) 2 4 = q11EdgeS001G035082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G035082E2AtanDown = N3.frac (2619625631) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2619625631 : Int) * (2619625631 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6862438446592148161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanDown) = N3.frac (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082E2AtanDown ^ 2) = (q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanDown) := pow_two q11EdgeS001G035082E2AtanDown
  have hBridge8 : (q11EdgeS001G035082E2AtanDown ^ 2) = N3.frac (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082E2AtanDown ^ 2)) = N3.frac (-6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082E2AtanH2 = N3.frac (162231623449033201765567006370152675655614259356418649596188908691) (((495 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_4ca1c8a2c253b158
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082E2AtanH3 = N3.frac (137364994004542877658527517171101051721763519) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_f7b82aad01997765
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6862438446592148161 : Int) * (137364994004542877658527517171101051721763519 : Int) * (((99 * 2 ^ 210 : Nat) : Int) : Int) = (-134665545153239281554988540605004867535318268261151375064676937 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082E2AtanDown ^ 2)) * q11EdgeS001G035082E2AtanH3) = N3.frac (-134665545153239281554988540605004867535318268261151375064676937) (((99 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 210 : Nat) : Int) + (-134665545153239281554988540605004867535318268261151375064676937 : Int) * 5) * (((495 * 2 ^ 210 : Nat) : Int) : Int) = (162231623449033201765567006370152675655614259356418649596188908691 : Int) * 5 * ((99 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G035082E2AtanDown ^ 2)) * q11EdgeS001G035082E2AtanH3)) = N3.frac (162231623449033201765567006370152675655614259356418649596188908691) (((495 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (162231623449033201765567006370152675655614259356418649596188908691 : Int) * ((495 * 2 ^ 210 : Nat) : Int) = (162231623449033201765567006370152675655614259356418649596188908691 : Int) * ((495 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G035082E2AtanDown ^ 2)) * q11EdgeS001G035082E2AtanH3)) = q11EdgeS001G035082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082E2AtanDown ^ 2) 2 3 q11EdgeS001G035082E2AtanH3 q11EdgeS001G035082E2AtanH2 q11EdgeS001G035082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4f16b74233fff3e8 : q11EdgeS001G035082E2AtanH1 = N3.frac (319427062687235590978903323034723534511743911702271016995685478117934818469783429631789) (((495 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS001G035082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082E2AtanH1_exact : hsum (-q11EdgeS001G035082E2AtanDown ^ 2) 1 5 = q11EdgeS001G035082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G035082E2AtanDown = N3.frac (2619625631) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2619625631 : Int) * (2619625631 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6862438446592148161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanDown) = N3.frac (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082E2AtanDown ^ 2) = (q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanDown) := pow_two q11EdgeS001G035082E2AtanDown
  have hBridge8 : (q11EdgeS001G035082E2AtanDown ^ 2) = N3.frac (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082E2AtanDown ^ 2)) = N3.frac (-6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082E2AtanH1 = N3.frac (319427062687235590978903323034723534511743911702271016995685478117934818469783429631789) (((495 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_4f16b74233fff3e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082E2AtanH2 = N3.frac (162231623449033201765567006370152675655614259356418649596188908691) (((495 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_4ca1c8a2c253b158
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-6862438446592148161 : Int) * (162231623449033201765567006370152675655614259356418649596188908691 : Int) * (((495 * 2 ^ 280 : Nat) : Int) : Int) = (-1113304530009705722807891591157085084253216741332004010863569488984388589075972567251 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((495 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082E2AtanDown ^ 2)) * q11EdgeS001G035082E2AtanH2) = N3.frac (-1113304530009705722807891591157085084253216741332004010863569488984388589075972567251) (((495 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 280 : Nat) : Int) + (-1113304530009705722807891591157085084253216741332004010863569488984388589075972567251 : Int) * 3) * (((495 * 2 ^ 280 : Nat) : Int) : Int) = (319427062687235590978903323034723534511743911702271016995685478117934818469783429631789 : Int) * 3 * ((495 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G035082E2AtanDown ^ 2)) * q11EdgeS001G035082E2AtanH2)) = N3.frac (319427062687235590978903323034723534511743911702271016995685478117934818469783429631789) (((495 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (319427062687235590978903323034723534511743911702271016995685478117934818469783429631789 : Int) * ((495 * 2 ^ 280 : Nat) : Int) = (319427062687235590978903323034723534511743911702271016995685478117934818469783429631789 : Int) * ((495 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G035082E2AtanDown ^ 2)) * q11EdgeS001G035082E2AtanH2)) = q11EdgeS001G035082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082E2AtanDown ^ 2) 1 4 q11EdgeS001G035082E2AtanH2 q11EdgeS001G035082E2AtanH1 q11EdgeS001G035082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_71039538eda3ae02 : q11EdgeS001G035082E2AtanH0 = N3.frac (1133089766359218512506619307962250485725553469900022513127346317893128821142608966453985508240227584081048851) (((495 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS001G035082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082E2AtanH0_exact : hsum (-q11EdgeS001G035082E2AtanDown ^ 2) 0 6 = q11EdgeS001G035082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G035082E2AtanDown = N3.frac (2619625631) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2619625631 : Int) * (2619625631 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6862438446592148161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanDown) = N3.frac (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082E2AtanDown ^ 2) = (q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanDown) := pow_two q11EdgeS001G035082E2AtanDown
  have hBridge8 : (q11EdgeS001G035082E2AtanDown ^ 2) = N3.frac (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082E2AtanDown ^ 2)) = N3.frac (-6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082E2AtanH0 = N3.frac (1133089766359218512506619307962250485725553469900022513127346317893128821142608966453985508240227584081048851) (((495 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_71039538eda3ae02
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082E2AtanH1 = N3.frac (319427062687235590978903323034723534511743911702271016995685478117934818469783429631789) (((495 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_4f16b74233fff3e8
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-6862438446592148161 : Int) * (319427062687235590978903323034723534511743911702271016995685478117934818469783429631789 : Int) * (((495 * 2 ^ 350 : Nat) : Int) : Int) = (-2192048555866885740737035212282549968746199738276643122760157603398002521191013540673675549284630763490029 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((495 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082E2AtanDown ^ 2)) * q11EdgeS001G035082E2AtanH1) = N3.frac (-2192048555866885740737035212282549968746199738276643122760157603398002521191013540673675549284630763490029) (((495 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 350 : Nat) : Int) + (-2192048555866885740737035212282549968746199738276643122760157603398002521191013540673675549284630763490029 : Int) * 1) * (((495 * 2 ^ 350 : Nat) : Int) : Int) = (1133089766359218512506619307962250485725553469900022513127346317893128821142608966453985508240227584081048851 : Int) * 1 * ((495 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G035082E2AtanDown ^ 2)) * q11EdgeS001G035082E2AtanH1)) = N3.frac (1133089766359218512506619307962250485725553469900022513127346317893128821142608966453985508240227584081048851) (((495 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1133089766359218512506619307962250485725553469900022513127346317893128821142608966453985508240227584081048851 : Int) * ((495 * 2 ^ 350 : Nat) : Int) = (1133089766359218512506619307962250485725553469900022513127346317893128821142608966453985508240227584081048851 : Int) * ((495 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G035082E2AtanDown ^ 2)) * q11EdgeS001G035082E2AtanH1)) = q11EdgeS001G035082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082E2AtanDown ^ 2) 0 5 q11EdgeS001G035082E2AtanH1 q11EdgeS001G035082E2AtanH0 q11EdgeS001G035082E2AtanH1_exact hBridge33
theorem q11EdgeS001G035082E2AtanP0_exact : (q11EdgeS001G035082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G035082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G035082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G035082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_13f4c44320851d39 : q11EdgeS001G035082E2AtanP1 = N3.frac (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS001G035082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082E2AtanP1_exact : (q11EdgeS001G035082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G035082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G035082E2AtanP1 = N3.frac (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_13f4c44320851d39
  have hBridge2 : q11EdgeS001G035082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G035082E2AtanDown = N3.frac (2619625631) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2619625631 : Int) * (2619625631 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6862438446592148161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanDown) = N3.frac (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082E2AtanDown ^ 2) = (q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanDown) := pow_two q11EdgeS001G035082E2AtanDown
  have hBridge10 : (q11EdgeS001G035082E2AtanDown ^ 2) = N3.frac (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6862438446592148161 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6862438446592148161 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082E2AtanP0 * (q11EdgeS001G035082E2AtanDown ^ 2)) = N3.frac (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6862438446592148161 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (6862438446592148161 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082E2AtanP0 * (q11EdgeS001G035082E2AtanDown ^ 2)) = q11EdgeS001G035082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082E2AtanDown ^ 2) 0 q11EdgeS001G035082E2AtanP0 q11EdgeS001G035082E2AtanP1 q11EdgeS001G035082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ab9fc8d922869a40 : q11EdgeS001G035082E2AtanP2 = N3.frac (47093061433266055527899835056575681921) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS001G035082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082E2AtanP2_exact : (q11EdgeS001G035082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G035082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G035082E2AtanP2 = N3.frac (47093061433266055527899835056575681921) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_ab9fc8d922869a40
  have hBridge2 : q11EdgeS001G035082E2AtanP1 = N3.frac (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_13f4c44320851d39
  have hBridge3 : q11EdgeS001G035082E2AtanDown = N3.frac (2619625631) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2619625631 : Int) * (2619625631 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6862438446592148161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanDown) = N3.frac (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082E2AtanDown ^ 2) = (q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanDown) := pow_two q11EdgeS001G035082E2AtanDown
  have hBridge10 : (q11EdgeS001G035082E2AtanDown ^ 2) = N3.frac (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6862438446592148161 : Int) * (6862438446592148161 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (47093061433266055527899835056575681921 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082E2AtanP1 * (q11EdgeS001G035082E2AtanDown ^ 2)) = N3.frac (47093061433266055527899835056575681921) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47093061433266055527899835056575681921 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (47093061433266055527899835056575681921 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082E2AtanP1 * (q11EdgeS001G035082E2AtanDown ^ 2)) = q11EdgeS001G035082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082E2AtanDown ^ 2) 1 q11EdgeS001G035082E2AtanP1 q11EdgeS001G035082E2AtanP2 q11EdgeS001G035082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2119ec2765ce7543 : q11EdgeS001G035082E2AtanP3 = N3.frac (323173235347370912524999172733873316244292155772841097281) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS001G035082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082E2AtanP3_exact : (q11EdgeS001G035082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G035082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G035082E2AtanP3 = N3.frac (323173235347370912524999172733873316244292155772841097281) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_2119ec2765ce7543
  have hBridge2 : q11EdgeS001G035082E2AtanP2 = N3.frac (47093061433266055527899835056575681921) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_ab9fc8d922869a40
  have hBridge3 : q11EdgeS001G035082E2AtanDown = N3.frac (2619625631) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2619625631 : Int) * (2619625631 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6862438446592148161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanDown) = N3.frac (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082E2AtanDown ^ 2) = (q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanDown) := pow_two q11EdgeS001G035082E2AtanDown
  have hBridge10 : (q11EdgeS001G035082E2AtanDown ^ 2) = N3.frac (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47093061433266055527899835056575681921 : Int) * (6862438446592148161 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (323173235347370912524999172733873316244292155772841097281 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082E2AtanP2 * (q11EdgeS001G035082E2AtanDown ^ 2)) = N3.frac (323173235347370912524999172733873316244292155772841097281) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (323173235347370912524999172733873316244292155772841097281 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (323173235347370912524999172733873316244292155772841097281 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082E2AtanP2 * (q11EdgeS001G035082E2AtanDown ^ 2)) = q11EdgeS001G035082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082E2AtanDown ^ 2) 2 q11EdgeS001G035082E2AtanP2 q11EdgeS001G035082E2AtanP3 q11EdgeS001G035082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_15549576eacb089a : q11EdgeS001G035082E2AtanP4 = N3.frac (2217756435157370752129023141123697298549231244452794615417573854826166250241) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS001G035082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082E2AtanP4_exact : (q11EdgeS001G035082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G035082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G035082E2AtanP4 = N3.frac (2217756435157370752129023141123697298549231244452794615417573854826166250241) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_15549576eacb089a
  have hBridge2 : q11EdgeS001G035082E2AtanP3 = N3.frac (323173235347370912524999172733873316244292155772841097281) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_2119ec2765ce7543
  have hBridge3 : q11EdgeS001G035082E2AtanDown = N3.frac (2619625631) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2619625631 : Int) * (2619625631 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6862438446592148161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanDown) = N3.frac (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082E2AtanDown ^ 2) = (q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanDown) := pow_two q11EdgeS001G035082E2AtanDown
  have hBridge10 : (q11EdgeS001G035082E2AtanDown ^ 2) = N3.frac (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (323173235347370912524999172733873316244292155772841097281 : Int) * (6862438446592148161 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (2217756435157370752129023141123697298549231244452794615417573854826166250241 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082E2AtanP3 * (q11EdgeS001G035082E2AtanDown ^ 2)) = N3.frac (2217756435157370752129023141123697298549231244452794615417573854826166250241) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2217756435157370752129023141123697298549231244452794615417573854826166250241 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (2217756435157370752129023141123697298549231244452794615417573854826166250241 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082E2AtanP3 * (q11EdgeS001G035082E2AtanDown ^ 2)) = q11EdgeS001G035082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082E2AtanDown ^ 2) 3 q11EdgeS001G035082E2AtanP3 q11EdgeS001G035082E2AtanP4 q11EdgeS001G035082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ec26c8eaebd2e20e : q11EdgeS001G035082E2AtanP5 = N3.frac (15219217025801087504310497592539331870973425344533877250349806948233724527658490485246473956801) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS001G035082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082E2AtanP5_exact : (q11EdgeS001G035082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G035082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G035082E2AtanP5 = N3.frac (15219217025801087504310497592539331870973425344533877250349806948233724527658490485246473956801) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_ec26c8eaebd2e20e
  have hBridge2 : q11EdgeS001G035082E2AtanP4 = N3.frac (2217756435157370752129023141123697298549231244452794615417573854826166250241) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_15549576eacb089a
  have hBridge3 : q11EdgeS001G035082E2AtanDown = N3.frac (2619625631) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2619625631 : Int) * (2619625631 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6862438446592148161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanDown) = N3.frac (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082E2AtanDown ^ 2) = (q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanDown) := pow_two q11EdgeS001G035082E2AtanDown
  have hBridge10 : (q11EdgeS001G035082E2AtanDown ^ 2) = N3.frac (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2217756435157370752129023141123697298549231244452794615417573854826166250241 : Int) * (6862438446592148161 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (15219217025801087504310497592539331870973425344533877250349806948233724527658490485246473956801 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082E2AtanP4 * (q11EdgeS001G035082E2AtanDown ^ 2)) = N3.frac (15219217025801087504310497592539331870973425344533877250349806948233724527658490485246473956801) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15219217025801087504310497592539331870973425344533877250349806948233724527658490485246473956801 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (15219217025801087504310497592539331870973425344533877250349806948233724527658490485246473956801 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082E2AtanP4 * (q11EdgeS001G035082E2AtanDown ^ 2)) = q11EdgeS001G035082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082E2AtanDown ^ 2) 4 q11EdgeS001G035082E2AtanP4 q11EdgeS001G035082E2AtanP5 q11EdgeS001G035082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d70fbdd43c1334ec : q11EdgeS001G035082E2AtanP6 = N3.frac (104440940044887188211878552917909894520938238216205678289881808966231417783478437641514167443963622756500105592961) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS001G035082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082E2AtanP6_exact : (q11EdgeS001G035082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G035082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G035082E2AtanP6 = N3.frac (104440940044887188211878552917909894520938238216205678289881808966231417783478437641514167443963622756500105592961) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_d70fbdd43c1334ec
  have hBridge2 : q11EdgeS001G035082E2AtanP5 = N3.frac (15219217025801087504310497592539331870973425344533877250349806948233724527658490485246473956801) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_ec26c8eaebd2e20e
  have hBridge3 : q11EdgeS001G035082E2AtanDown = N3.frac (2619625631) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2619625631 : Int) * (2619625631 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6862438446592148161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanDown) = N3.frac (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082E2AtanDown ^ 2) = (q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanDown) := pow_two q11EdgeS001G035082E2AtanDown
  have hBridge10 : (q11EdgeS001G035082E2AtanDown ^ 2) = N3.frac (6862438446592148161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15219217025801087504310497592539331870973425344533877250349806948233724527658490485246473956801 : Int) * (6862438446592148161 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (104440940044887188211878552917909894520938238216205678289881808966231417783478437641514167443963622756500105592961 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082E2AtanP5 * (q11EdgeS001G035082E2AtanDown ^ 2)) = N3.frac (104440940044887188211878552917909894520938238216205678289881808966231417783478437641514167443963622756500105592961) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104440940044887188211878552917909894520938238216205678289881808966231417783478437641514167443963622756500105592961 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (104440940044887188211878552917909894520938238216205678289881808966231417783478437641514167443963622756500105592961 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082E2AtanP5 * (q11EdgeS001G035082E2AtanDown ^ 2)) = q11EdgeS001G035082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082E2AtanDown ^ 2) 5 q11EdgeS001G035082E2AtanP5 q11EdgeS001G035082E2AtanP6 q11EdgeS001G035082E2AtanP5_exact hBridge19
def q11EdgeS001G035082E2AtanSeries : QI := ⟨((45556106228692290544454993602391996498011155390587574830088215973612253850801131300026364844927602921009523523369039590875198236537922675727 : Rat) / (6435 * 2 ^ 455)), ((45556106229237059985029978215937766023466312357806084400064484292865905125981135161733037812887240500110167183726084017518950348123867814897 : Rat) / (6435 * 2 ^ 455))⟩
def q11EdgeS001G035082E2AtanShifted : QI := ⟨((18331580135394822837292130892639907009708071037160427461887292675941525802484204760261221675160435138420480194589779669119093508895306949707571057565872351 : Rat) / (613689422607421875 * 2 ^ 455)), ((18331580135446776099790256889649316007498454474830266626591528034293758883821687170332488889518395341788789000976810268141570645428972014524102006332477217 : Rat) / (613689422607421875 * 2 ^ 455))⟩
def q11EdgeS001G035082E2AtanPositive : QI := ⟨((71352744510960114137420455044806767346045681731794320882104430485832947126605100231088193363376049986849699252731466430744965602833713371441480820364390623 : Rat) / (613689422607421875 * 2 ^ 455)), ((71352744511012067400204055113522855441778258693863531944914481405465874282522135218779541987585677404366203823970979240728350138447964548013522948420554529 : Rat) / (613689422607421875 * 2 ^ 455))⟩
def q11EdgeS001G035082E2AtanValue : QI := ⟨((687042887945 : Rat) / 549755813888), ((343521443973 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_6d382c8108023954 : q11EdgeS001G035082E2AtanSeries.lo = N3.frac (45556106228692290544454993602391996498011155390587574830088215973612253850801131300026364844927602921009523523369039590875198236537922675727) (((6435 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G035082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b066d8939e5a55ad : q11EdgeS001G035082E2AtanSeries.hi = N3.frac (45556106229237059985029978215937766023466312357806084400064484292865905125981135161733037812887240500110167183726084017518950348123867814897) (((6435 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G035082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082E2AtanSeries_exact : atser q11EdgeS001G035082E2AtanRatio = q11EdgeS001G035082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G035082E2AtanRatio q11EdgeS001G035082E2AtanDown q11EdgeS001G035082E2AtanUp q11EdgeS001G035082E2AtanH0 q11EdgeS001G035082E2AtanP6 q11EdgeS001G035082E2AtanSeries
    q11EdgeS001G035082E2AtanDown_exact q11EdgeS001G035082E2AtanUp_exact q11EdgeS001G035082E2AtanH0_exact q11EdgeS001G035082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082E2AtanDown = N3.frac (2619625631) (34359738368) := rfl
  have hBridge5 : q11EdgeS001G035082E2AtanUp = N3.frac (83828020193) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G035082E2AtanH0 = N3.frac (1133089766359218512506619307962250485725553469900022513127346317893128821142608966453985508240227584081048851) (((495 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_71039538eda3ae02
  have hBridge7 : q11EdgeS001G035082E2AtanP6 = N3.frac (104440940044887188211878552917909894520938238216205678289881808966231417783478437641514167443963622756500105592961) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_d70fbdd43c1334ec
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (2619625631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2619625631 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G035082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (2619625631 : Int) * (1133089766359218512506619307962250485725553469900022513127346317893128821142608966453985508240227584081048851 : Int) * (((495 * 2 ^ 385 : Nat) : Int) : Int) = (2968270994178410368492033996297393752848859501411085982865430381366314178649993154733279619488661884531923151442699981 : Int) * 34359738368 * ((495 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanH0) = N3.frac (2968270994178410368492033996297393752848859501411085982865430381366314178649993154733279619488661884531923151442699981) (((495 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2619625631 : Int) * (104440940044887188211878552917909894520938238216205678289881808966231417783478437641514167443963622756500105592961 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (273596163467320768743358115882946598635556274999156114415914634728585435503069323581545702685832862404542548465527088783391 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanP6) = N3.frac (273596163467320768743358115882946598635556274999156114415914634728585435503069323581545702685832862404542548465527088783391) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (273596163467320768743358115882946598635556274999156114415914634728585435503069323581545702685832862404542548465527088783391 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (273596163467320768743358115882946598635556274999156114415914634728585435503069323581545702685832862404542548465527088783391 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanP6) / (13 : Rat)) = N3.frac (273596163467320768743358115882946598635556274999156114415914634728585435503069323581545702685832862404542548465527088783391) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((2968270994178410368492033996297393752848859501411085982865430381366314178649993154733279619488661884531923151442699981 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (273596163467320768743358115882946598635556274999156114415914634728585435503069323581545702685832862404542548465527088783391 : Int) * ((495 * 2 ^ 385 : Nat) : Int)) * (((6435 * 2 ^ 455 : Nat) : Int) : Int) = (45556106228692290544454993602391996498011155390587574830088215973612253850801131300026364844927602921009523523369039590875198236537922675727 : Int) * ((495 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanH0) - ((q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanP6) / (13 : Rat))) = N3.frac (45556106228692290544454993602391996498011155390587574830088215973612253850801131300026364844927602921009523523369039590875198236537922675727) (((6435 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((2968270994178410368492033996297393752848859501411085982865430381366314178649993154733279619488661884531923151442699981 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (273596163467320768743358115882946598635556274999156114415914634728585435503069323581545702685832862404542548465527088783391 : Int) * ((495 * 2 ^ 385 : Nat) : Int)) * (((6435 * 2 ^ 455 : Nat) : Int) : Int) = (45556106228692561404656826249953052422545879507720224030800465138165525606289512599607512883557948651255182497902820087998179108355818232817 : Int) * ((495 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanH0) + ((q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanP6) / (13 : Rat))) = N3.frac (45556106228692561404656826249953052422545879507720224030800465138165525606289512599607512883557948651255182497902820087998179108355818232817) (((6435 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((83828020193 : Int) * 34359738368 - (2619625631 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS001G035082E2AtanUp - q11EdgeS001G035082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((45556106228692561404656826249953052422545879507720224030800465138165525606289512599607512883557948651255182497902820087998179108355818232817 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 455 : Nat) : Int)) * (((6435 * 2 ^ 455 : Nat) : Int) : Int) = (45556106229237059985029978215937766023466312357806084400064484292865905125981135161733037812887240500110167183726084017518950348123867814897 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanH0) + ((q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G035082E2AtanUp - q11EdgeS001G035082E2AtanDown)) = N3.frac (45556106229237059985029978215937766023466312357806084400064484292865905125981135161733037812887240500110167183726084017518950348123867814897) (((6435 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G035082E2AtanSeries.lo = N3.frac (45556106228692290544454993602391996498011155390587574830088215973612253850801131300026364844927602921009523523369039590875198236537922675727) (((6435 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_6d382c8108023954
  have hBridge52 : q11EdgeS001G035082E2AtanSeries.hi = N3.frac (45556106229237059985029978215937766023466312357806084400064484292865905125981135161733037812887240500110167183726084017518950348123867814897) (((6435 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b066d8939e5a55ad
  have hInt53 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (45556106228692290544454993602391996498011155390587574830088215973612253850801131300026364844927602921009523523369039590875198236537922675727 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) = (45556106228692290544454993602391996498011155390587574830088215973612253850801131300026364844927602921009523523369039590875198236537922675727 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanH0) - ((q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanP6) / (13 : Rat))) = q11EdgeS001G035082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (45556106229237059985029978215937766023466312357806084400064484292865905125981135161733037812887240500110167183726084017518950348123867814897 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) = (45556106229237059985029978215937766023466312357806084400064484292865905125981135161733037812887240500110167183726084017518950348123867814897 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanH0) + ((q11EdgeS001G035082E2AtanDown * q11EdgeS001G035082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G035082E2AtanUp - q11EdgeS001G035082E2AtanDown)) = q11EdgeS001G035082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4215e5adaeeb199a : q11EdgeS001G035082E2AtanShifted.lo = N3.frac (18331580135394822837292130892639907009708071037160427461887292675941525802484204760261221675160435138420480194589779669119093508895306949707571057565872351) (((613689422607421875 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G035082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3b754c4c31828d2e : q11EdgeS001G035082E2AtanShifted.hi = N3.frac (18331580135446776099790256889649316007498454474830266626591528034293758883821687170332488889518395341788789000976810268141570645428972014524102006332477217) (((613689422607421875 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G035082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082E2AtanShifted_exact : atanS q11EdgeS001G035082E2AtanReduced = q11EdgeS001G035082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G035082E2AtanReduced q11EdgeS001G035082E2AtanRatio q11EdgeS001G035082E2AtanIndex q11EdgeS001G035082E2AtanSeries q11EdgeS001G035082E2AtanShifted
    q11EdgeS001G035082E2AtanIndex_exact q11EdgeS001G035082E2AtanRatio_exact q11EdgeS001G035082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G035082E2AtanSeries.lo = N3.frac (45556106228692290544454993602391996498011155390587574830088215973612253850801131300026364844927602921009523523369039590875198236537922675727) (((6435 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_6d382c8108023954
  have hBridge9 : q11EdgeS001G035082E2AtanSeries.hi = N3.frac (45556106229237059985029978215937766023466312357806084400064484292865905125981135161733037812887240500110167183726084017518950348123867814897) (((6435 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b066d8939e5a55ad
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) + (45556106228692290544454993602391996498011155390587574830088215973612253850801131300026364844927602921009523523369039590875198236537922675727 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 455 : Nat) : Int) : Int) = (18331580135394822837292130892639907009708071037160427461887292675941525802484204760261221675160435138420480194589779669119093508895306949707571057565872351 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G035082E2AtanSeries.lo) = N3.frac (18331580135394822837292130892639907009708071037160427461887292675941525802484204760261221675160435138420480194589779669119093508895306949707571057565872351) (((613689422607421875 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) + (45556106229237059985029978215937766023466312357806084400064484292865905125981135161733037812887240500110167183726084017518950348123867814897 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 455 : Nat) : Int) : Int) = (18331580135446776099790256889649316007498454474830266626591528034293758883821687170332488889518395341788789000976810268141570645428972014524102006332477217 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G035082E2AtanSeries.hi) = N3.frac (18331580135446776099790256889649316007498454474830266626591528034293758883821687170332488889518395341788789000976810268141570645428972014524102006332477217) (((613689422607421875 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G035082E2AtanShifted.lo = N3.frac (18331580135394822837292130892639907009708071037160427461887292675941525802484204760261221675160435138420480194589779669119093508895306949707571057565872351) (((613689422607421875 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_4215e5adaeeb199a
  have hBridge21 : q11EdgeS001G035082E2AtanShifted.hi = N3.frac (18331580135446776099790256889649316007498454474830266626591528034293758883821687170332488889518395341788789000976810268141570645428972014524102006332477217) (((613689422607421875 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_3b754c4c31828d2e
  have hInt22 : (((613689422607421875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (18331580135394822837292130892639907009708071037160427461887292675941525802484204760261221675160435138420480194589779669119093508895306949707571057565872351 : Int) * ((613689422607421875 * 2 ^ 455 : Nat) : Int) = (18331580135394822837292130892639907009708071037160427461887292675941525802484204760261221675160435138420480194589779669119093508895306949707571057565872351 : Int) * ((613689422607421875 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G035082E2AtanSeries.lo) = q11EdgeS001G035082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (18331580135446776099790256889649316007498454474830266626591528034293758883821687170332488889518395341788789000976810268141570645428972014524102006332477217 : Int) * ((613689422607421875 * 2 ^ 455 : Nat) : Int) = (18331580135446776099790256889649316007498454474830266626591528034293758883821687170332488889518395341788789000976810268141570645428972014524102006332477217 : Int) * ((613689422607421875 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G035082E2AtanSeries.hi) = q11EdgeS001G035082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G035082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7c88c625b8ae3b9d : q11EdgeS001G035082E2AtanPositive.lo = N3.frac (71352744510960114137420455044806767346045681731794320882104430485832947126605100231088193363376049986849699252731466430744965602833713371441480820364390623) (((613689422607421875 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G035082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af4b73bcbf236055 : q11EdgeS001G035082E2AtanPositive.hi = N3.frac (71352744511012067400204055113522855441778258693863531944914481405465874282522135218779541987585677404366203823970979240728350138447964548013522948420554529) (((613689422607421875 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G035082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082E2AtanPositive_exact : atanP q11EdgeS001G035082E2AtanMagnitude = q11EdgeS001G035082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G035082E2AtanMagnitude q11EdgeS001G035082E2AtanReduced q11EdgeS001G035082E2AtanShifted q11EdgeS001G035082E2AtanPositive
    q11EdgeS001G035082E2AtanReduced_exact q11EdgeS001G035082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082E2AtanMagnitude = N3.frac (1995867812618773236329) (663786144050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt7 : (1 : Int) * 663786144050000000000 < (1995867812618773236329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1332081668568773236328 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G035082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G035082E2AtanShifted.lo = N3.frac (18331580135394822837292130892639907009708071037160427461887292675941525802484204760261221675160435138420480194589779669119093508895306949707571057565872351) (((613689422607421875 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_4215e5adaeeb199a
  have hBridge24 : q11EdgeS001G035082E2AtanShifted.hi = N3.frac (18331580135446776099790256889649316007498454474830266626591528034293758883821687170332488889518395341788789000976810268141570645428972014524102006332477217) (((613689422607421875 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_3b754c4c31828d2e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 455 : Nat) : Int) - (18331580135446776099790256889649316007498454474830266626591528034293758883821687170332488889518395341788789000976810268141570645428972014524102006332477217 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 455 : Nat) : Int) : Int) = (71352744510960114137420455044806767346045681731794320882104430485832947126605100231088193363376049986849699252731466430744965602833713371441480820364390623 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G035082E2AtanShifted.hi) = N3.frac (71352744510960114137420455044806767346045681731794320882104430485832947126605100231088193363376049986849699252731466430744965602833713371441480820364390623) (((613689422607421875 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 455 : Nat) : Int) - (18331580135394822837292130892639907009708071037160427461887292675941525802484204760261221675160435138420480194589779669119093508895306949707571057565872351 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 455 : Nat) : Int) : Int) = (71352744511012067400204055113522855441778258693863531944914481405465874282522135218779541987585677404366203823970979240728350138447964548013522948420554529 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G035082E2AtanShifted.lo) = N3.frac (71352744511012067400204055113522855441778258693863531944914481405465874282522135218779541987585677404366203823970979240728350138447964548013522948420554529) (((613689422607421875 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G035082E2AtanPositive.lo = N3.frac (71352744510960114137420455044806767346045681731794320882104430485832947126605100231088193363376049986849699252731466430744965602833713371441480820364390623) (((613689422607421875 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_7c88c625b8ae3b9d
  have hBridge46 : q11EdgeS001G035082E2AtanPositive.hi = N3.frac (71352744511012067400204055113522855441778258693863531944914481405465874282522135218779541987585677404366203823970979240728350138447964548013522948420554529) (((613689422607421875 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_af4b73bcbf236055
  have hInt47 : (((613689422607421875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (71352744510960114137420455044806767346045681731794320882104430485832947126605100231088193363376049986849699252731466430744965602833713371441480820364390623 : Int) * ((613689422607421875 * 2 ^ 455 : Nat) : Int) = (71352744510960114137420455044806767346045681731794320882104430485832947126605100231088193363376049986849699252731466430744965602833713371441480820364390623 : Int) * ((613689422607421875 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G035082E2AtanShifted.hi) = q11EdgeS001G035082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (71352744511012067400204055113522855441778258693863531944914481405465874282522135218779541987585677404366203823970979240728350138447964548013522948420554529 : Int) * ((613689422607421875 * 2 ^ 455 : Nat) : Int) = (71352744511012067400204055113522855441778258693863531944914481405465874282522135218779541987585677404366203823970979240728350138447964548013522948420554529 : Int) * ((613689422607421875 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G035082E2AtanShifted.lo) = q11EdgeS001G035082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G035082E2AtanValue_exact : atanI q11EdgeS001G035082E2AtanArgument = q11EdgeS001G035082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G035082E2AtanArgument q11EdgeS001G035082E2AtanMagnitude q11EdgeS001G035082E2AtanPositive q11EdgeS001G035082E2AtanValue
    q11EdgeS001G035082E2AtanMagnitude_exact q11EdgeS001G035082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082E2AtanArgument = N3.frac (1995867812618773236329) (663786144050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt7 : (0 : Int) * 663786144050000000000 ≤ (1995867812618773236329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1995867812618773236329 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G035082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G035082E2AtanPositive.lo = N3.frac (71352744510960114137420455044806767346045681731794320882104430485832947126605100231088193363376049986849699252731466430744965602833713371441480820364390623) (((613689422607421875 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_7c88c625b8ae3b9d
  have hBridge10 : q11EdgeS001G035082E2AtanPositive.hi = N3.frac (71352744511012067400204055113522855441778258693863531944914481405465874282522135218779541987585677404366203823970979240728350138447964548013522948420554529) (((613689422607421875 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_af4b73bcbf236055
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1374085775890 : Int) * ((613689422607421875 * 2 ^ 455 : Nat) : Int) ≤ (71352744510960114137420455044806767346045681731794320882104430485832947126605100231088193363376049986849699252731466430744965602833713371441480820364390623 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20875209617056411465203612552891629057128497041104722271819462186268959247740646593638935726035034809017467977932146756298816411530368326734983361040744448 rfl
  have hInt13 : (71352744510960114137420455044806767346045681731794320882104430485832947126605100231088193363376049986849699252731466430744965602833713371441480820364390623 : Int) * 1099511627776 < ((1374085775890 : Int)+1) * ((613689422607421875 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36219604724279408123235092326982750564034615215034092644091053337747322722592796236000217244461407383164011838185075594803419446381439673265016638959255551 rfl
  have hBridge14 : (rdn q11EdgeS001G035082E2AtanPositive.lo) = N3.frac (1374085775890) 1099511627776 := root129_rdn_cert (1374085775890 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1374085775892 : Int)-1) * ((613689422607421875 * 2 ^ 455 : Nat) : Int) < (71352744511012067400204055113522855441778258693863531944914481405465874282522135218779541987585677404366203823970979240728350138447964548013522948420554529 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20903611807190984268176384210959064191880649627351970694954440272225966601466053841425346039589709086137671835849838672167735729667796278214798397358997503 rfl
  have hInt17 : (71352744511012067400204055113522855441778258693863531944914481405465874282522135218779541987585677404366203823970979240728350138447964548013522948420554529 : Int) * 1099511627776 ≤ (1374085775892 : Int) * ((613689422607421875 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36191202534144835320262320668915315429282462628786844220956075251790315368867388988213806930906733106043807980267383678934500128244011721785201602641002496 rfl
  have hBridge18 : (rup q11EdgeS001G035082E2AtanPositive.hi) = N3.frac (1374085775892) 1099511627776 := root129_rup_cert (1374085775892 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G035082E2AtanValue.lo = N3.frac (687042887945) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G035082E2AtanValue.hi = N3.frac (343521443973) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1374085775890 : Int) * 549755813888 = (687042887945 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G035082E2AtanPositive.lo) = q11EdgeS001G035082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1374085775892 : Int) * 274877906944 = (343521443973 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G035082E2AtanPositive.hi) = q11EdgeS001G035082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G035082E2 : EV := ⟨⟨((-635853711583 : Rat) / 1099511627776), ((-317926855729 : Rat) / 549755813888)⟩, ⟨((-1911522125785 : Rat) / 2199023255552), ((-238940265645 : Rat) / 274877906944)⟩, ⟨((687042887945 : Rat) / 549755813888), ((343521443973 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G035082E2AtU_exact : edge q11EdgeS001G035082E2U q11EdgeS001G035082Y = q11EdgeS001G035082E2 := by
  refine q11Edge082_exact q11EdgeS001G035082E2U q11EdgeS001G035082Y q11EdgeS001G035082E2LogArgument q11EdgeS001G035082E2AtanArgument q11EdgeS001G035082E2LogValue q11EdgeS001G035082E2AtanValue q11EdgeS001G035082E2
    q11EdgeS001G035082E2LogArgument_exact q11EdgeS001G035082E2AtanArgument_exact q11EdgeS001G035082E2LogValue_exact q11EdgeS001G035082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082E2U = N3.frac (1995867812618773236329) (5016804105376814605000) := rfl
  have hBridge5 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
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
  have hInt17 : 0 < (5016804105376814605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5016804105376814604999 rfl
  have hInt18 : (0 : Int) * 5016804105376814605000 ≤ (1995867812618773236329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1995867812618773236329 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G035082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003360821075362921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003360821075362920 rfl
  have hInt22 : (0 : Int) * 1003360821075362921 ≤ (132757228810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132757228810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G035082E2LogValue.lo = N3.frac (-1911522125785) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G035082E2LogValue.hi = N3.frac (-238940265645) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1911522125785 : Int) * (2199023255552 : Int) = (-1911522125785 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082E2LogValue.lo) = N3.frac (-1911522125785) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-238940265645 : Int) * (274877906944 : Int) = (-238940265645 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082E2LogValue.hi) = N3.frac (-238940265645) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G035082E2AtanValue.lo = N3.frac (687042887945) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G035082E2AtanValue.hi = N3.frac (343521443973) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1911522125785 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4110545381337 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4110545381337) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11032068896272361720386640936960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1995867812618773236329 : Int) * (-4110545381337 : Int) * (11032068896272361720386640936960000 : Int) = (-8204105218919279293331118926991873 : Int) * 5016804105376814605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082E2LogValue.lo) - (1 : Rat))) = N3.frac (-8204105218919279293331118926991873) (11032068896272361720386640936960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4309401912606391297026031616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (132757228810000000 : Int) * (687042887945 : Int) * (4309401912606391297026031616 : Int) = (712577420915605903870703125 : Int) * 1003360821075362921 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G035082Y * q11EdgeS001G035082E2AtanValue.lo) = N3.frac (712577420915605903870703125) (4309401912606391297026031616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11032068896272361720386640936960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4309401912606391297026031616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11032068896272361720386640936960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8204105218919279293331118926991873 : Int) * 4309401912606391297026031616 + (712577420915605903870703125 : Int) * 11032068896272361720386640936960000) * (11032068896272361720386640936960000 : Int) = (-6379907021375328179422118926991873 : Int) * 11032068896272361720386640936960000 * 4309401912606391297026031616 := rfl
  have hBridge57 : ((q11EdgeS001G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082E2AtanValue.lo)) = N3.frac (-6379907021375328179422118926991873) (11032068896272361720386640936960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-238940265645 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-513818172589 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082E2LogValue.hi) - (1 : Rat)) = N3.frac (-513818172589) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1379008612034045215048330117120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1995867812618773236329 : Int) * (-513818172589 : Int) * (1379008612034045215048330117120000 : Int) = (-1025513152208982738805548206785781 : Int) * 5016804105376814605000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082E2LogValue.hi) - (1 : Rat))) = N3.frac (-1025513152208982738805548206785781) (1379008612034045215048330117120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2154700956303195648513015808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (132757228810000000 : Int) * (343521443973 : Int) * (2154700956303195648513015808 : Int) = (356288710458321534860390625 : Int) * 1003360821075362921 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G035082Y * q11EdgeS001G035082E2AtanValue.hi) = N3.frac (356288710458321534860390625) (2154700956303195648513015808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1379008612034045215048330117120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2154700956303195648513015808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1379008612034045215048330117120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1025513152208982738805548206785781 : Int) * 2154700956303195648513015808 + (356288710458321534860390625 : Int) * 1379008612034045215048330117120000) * (1379008612034045215048330117120000 : Int) = (-797488377515656956494898206785781 : Int) * 1379008612034045215048330117120000 * 2154700956303195648513015808 := rfl
  have hBridge77 : ((q11EdgeS001G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082E2AtanValue.hi)) = N3.frac (-797488377515656956494898206785781) (1379008612034045215048330117120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11032068896272361720386640936960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-635853711583 : Int) * 11032068896272361720386640936960000 ≤ (-6379907021375328179422118926991873 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2232720366360309140051939454615552 rfl
  have hInt80 : (-6379907021375328179422118926991873 : Int) * 1099511627776 < ((-635853711583 : Int)+1) * 11032068896272361720386640936960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8799348529912052580334701482344447 rfl
  have hBridge81 : (rdn ((q11EdgeS001G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082E2AtanValue.lo))) = N3.frac (-635853711583) 1099511627776 := root129_rdn_cert (-635853711583 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1379008612034045215048330117120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-635853711458 : Int)-1) * 1379008612034045215048330117120000 < (-797488377515656956494898206785781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1090682092176960248542639836626943 rfl
  have hInt84 : (-797488377515656956494898206785781 : Int) * 1099511627776 ≤ (-635853711458 : Int) * 1379008612034045215048330117120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 288326519857084966505690280493056 rfl
  have hBridge85 : (rup ((q11EdgeS001G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082E2AtanValue.hi))) = N3.frac (-635853711458) 1099511627776 := root129_rup_cert (-635853711458 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G035082E2.g.lo = N3.frac (-635853711583) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-635853711583 : Int) * 1099511627776 = (-635853711583 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082E2AtanValue.lo))) = q11EdgeS001G035082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G035082E2.g.hi = N3.frac (-317926855729) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-635853711458 : Int) * 549755813888 = (-317926855729 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082E2AtanValue.hi))) = q11EdgeS001G035082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G035082E2.l.lo = N3.frac (-1911522125785) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1911522125785 : Int) * 2199023255552 = (-1911522125785 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082E2LogValue.lo) = q11EdgeS001G035082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G035082E2.l.hi = N3.frac (-238940265645) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-238940265645 : Int) * 274877906944 = (-238940265645 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082E2LogValue.hi) = q11EdgeS001G035082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G035082E2.a.lo = N3.frac (687042887945) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (687042887945 : Int) * 549755813888 = (687042887945 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G035082E2AtanValue.lo = q11EdgeS001G035082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G035082E2.a.hi = N3.frac (343521443973) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (343521443973 : Int) * 274877906944 = (343521443973 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G035082E2AtanValue.hi = q11EdgeS001G035082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G035082E2_exact : edge (q11EdgeS001G035082X - 2) q11EdgeS001G035082Y = q11EdgeS001G035082E2 := by
  rw [q11EdgeS001G035082E2U_exact]
  exact q11EdgeS001G035082E2AtU_exact

end Li2Lean.P0.Q11Data
end
