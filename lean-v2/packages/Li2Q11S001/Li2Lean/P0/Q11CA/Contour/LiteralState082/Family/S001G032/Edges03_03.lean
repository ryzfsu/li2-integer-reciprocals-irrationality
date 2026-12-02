/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G032.Coordinates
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
def q11EdgeS001G032082P03U : Rat := ((2223747551623020138351 : Rat) / 1253873127421284651250)
def q11EdgeS001G032082P03LogArgument : Rat := ((4970442007736825164676745199592899180999201 : Rat) / 1572197819669233135217364674878834126562500)
def q11EdgeS001G032082P03AtanArgument : Rat := ((2223747551623020138351 : Rat) / 159338741012500000000)
theorem q11EdgeS001G032082P03U_exact : q11EdgeS001G032082X - pinnedEdge 3 = q11EdgeS001G032082P03U := by
  have hBridge1 : q11EdgeS001G032082X = N3.frac (12029673025045292181529) (5015492509685138605000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253873127421284651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029673025045292181529 : Int) * 32 - (20 : Int) * 5015492509685138605000) * (1253873127421284651250 : Int) = (2223747551623020138351 : Int) * 5015492509685138605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G032082X - pinnedEdge 3) = N3.frac (2223747551623020138351) (1253873127421284651250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G032082P03U = N3.frac (2223747551623020138351) (1253873127421284651250) := rfl
  have hInt9 : (1253873127421284651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1253873127421284651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2223747551623020138351 : Int) * 1253873127421284651250 = (2223747551623020138351 : Int) * 1253873127421284651250 := rfl
  have hBridge12 : (q11EdgeS001G032082X - pinnedEdge 3) = q11EdgeS001G032082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G032082P03LogArgument_exact : q11EdgeS001G032082P03U ^ 2 + q11EdgeS001G032082Y ^ 2 = q11EdgeS001G032082P03LogArgument := by
  have hBridge1 : q11EdgeS001G032082P03U = N3.frac (2223747551623020138351) (1253873127421284651250) := rfl
  have hInt2 : (1253873127421284651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253873127421284651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1572197819669233135217364674878834126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2223747551623020138351 : Int) * (2223747551623020138351 : Int) * (1572197819669233135217364674878834126562500 : Int) = (4945053173349376615151588949592899180999201 : Int) * 1253873127421284651250 * 1253873127421284651250 := rfl
  have hBridge6 : (q11EdgeS001G032082P03U * q11EdgeS001G032082P03U) = N3.frac (4945053173349376615151588949592899180999201) (1572197819669233135217364674878834126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P03U ^ 2) = (q11EdgeS001G032082P03U * q11EdgeS001G032082P03U) := pow_two q11EdgeS001G032082P03U
  have hBridge8 : (q11EdgeS001G032082P03U ^ 2) = N3.frac (4945053173349376615151588949592899180999201) (1572197819669233135217364674878834126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
  have hInt10 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006206604588309206539113391922453841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127470992810000000 : Int) * (127470992810000000 : Int) * (1006206604588309206539113391922453841 : Int) = (16248854007967071696100000000000000 : Int) * 1003098501937027721 * 1003098501937027721 := rfl
  have hBridge14 : (q11EdgeS001G032082Y * q11EdgeS001G032082Y) = N3.frac (16248854007967071696100000000000000) (1006206604588309206539113391922453841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G032082Y ^ 2) = (q11EdgeS001G032082Y * q11EdgeS001G032082Y) := pow_two q11EdgeS001G032082Y
  have hBridge16 : (q11EdgeS001G032082Y ^ 2) = N3.frac (16248854007967071696100000000000000) (1006206604588309206539113391922453841) := hBridge15.trans hBridge14
  have hInt17 : (1572197819669233135217364674878834126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006206604588309206539113391922453841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1572197819669233135217364674878834126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4945053173349376615151588949592899180999201 : Int) * 1006206604588309206539113391922453841 + (16248854007967071696100000000000000 : Int) * 1572197819669233135217364674878834126562500) * (1572197819669233135217364674878834126562500 : Int) = (4970442007736825164676745199592899180999201 : Int) * 1572197819669233135217364674878834126562500 * 1006206604588309206539113391922453841 := rfl
  have hBridge21 : ((q11EdgeS001G032082P03U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = N3.frac (4970442007736825164676745199592899180999201) (1572197819669233135217364674878834126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G032082P03LogArgument = N3.frac (4970442007736825164676745199592899180999201) (1572197819669233135217364674878834126562500) := rfl
  have hInt23 : (1572197819669233135217364674878834126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1572197819669233135217364674878834126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4970442007736825164676745199592899180999201 : Int) * 1572197819669233135217364674878834126562500 = (4970442007736825164676745199592899180999201 : Int) * 1572197819669233135217364674878834126562500 := rfl
  have hBridge26 : ((q11EdgeS001G032082P03U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = q11EdgeS001G032082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G032082P03AtanArgument_exact : q11EdgeS001G032082P03U / q11EdgeS001G032082Y = q11EdgeS001G032082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G032082P03U = N3.frac (2223747551623020138351) (1253873127421284651250) := rfl
  have hBridge2 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
  have hInt3 : (1253873127421284651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (159338741012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (127470992810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2223747551623020138351 : Int) * 1003098501937027721 * (159338741012500000000 : Int) = (2223747551623020138351 : Int) * 1253873127421284651250 * (127470992810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G032082P03U / q11EdgeS001G032082Y) = N3.frac (2223747551623020138351) (159338741012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G032082P03AtanArgument = N3.frac (2223747551623020138351) (159338741012500000000) := rfl
  have hInt10 : (159338741012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (159338741012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2223747551623020138351 : Int) * 159338741012500000000 = (2223747551623020138351 : Int) * 159338741012500000000 := rfl
  have hBridge13 : (q11EdgeS001G032082P03U / q11EdgeS001G032082Y) = q11EdgeS001G032082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G032082P03LogK : Int := 2
def q11EdgeS001G032082P03LogDown : Rat := ((434507883989 : Rat) / 549755813888)
def q11EdgeS001G032082P03LogUp : Rat := ((869015767979 : Rat) / 1099511627776)
def q11EdgeS001G032082P03LogY : Rat := ((-115247929899 : Rat) / 984263697877)
theorem q11EdgeS001G032082P03LogK_exact : logRed q11EdgeS001G032082P03LogArgument = q11EdgeS001G032082P03LogK := by
  have hBridge1 : q11EdgeS001G032082P03LogArgument = N3.frac (4970442007736825164676745199592899180999201) (1572197819669233135217364674878834126562500) := rfl
  have hInt2 : (1572197819669233135217364674878834126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-409449771964332913631493528627109580859199 : Int) * 4970442007736825164676745199592899180999201 + (1294459463795687246105623293733034212026824 : Int) * 1572197819669233135217364674878834126562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G032082P03LogArgument.num = (4970442007736825164676745199592899180999201 : Int) ∧ q11EdgeS001G032082P03LogArgument.den = (1572197819669233135217364674878834126562500 : Nat) := N3.canonical hInt2 (-409449771964332913631493528627109580859199) (1294459463795687246105623293733034212026824) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4970442007736825164676745199592899180999201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4970442007736825164676745199592899180999201 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4970442007736825164676745199592899180999201 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1572197819669233135217364674878834126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1572197819669233135217364674878834126562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1572197819669233135217364674878834126562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1572197819669233135217364674878834126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3144395639338466270434729349757668253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4970442007736825164676745199592899180999201 : Int) * 1 * (3144395639338466270434729349757668253125000 : Int) = (4970442007736825164676745199592899180999201 : Int) * 1572197819669233135217364674878834126562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G032082P03LogArgument / pow2z (1 : Int)) = N3.frac (4970442007736825164676745199592899180999201) (3144395639338466270434729349757668253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3144395639338466270434729349757668253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3144395639338466270434729349757668253124999 rfl
  have hInt41 : (4 : Int) * 3144395639338466270434729349757668253125000 < (4970442007736825164676745199592899180999201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2333743465856610412291318199748024530497602 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G032082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G032082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G032082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4970442007736825164676745199592899180999201 : Int) - (Nat.log2 1572197819669233135217364674878834126562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G032082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G032082P03LogDown_exact : rdn (q11EdgeS001G032082P03LogArgument / pow2z q11EdgeS001G032082P03LogK) = q11EdgeS001G032082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G032082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G032082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G032082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P03LogArgument = N3.frac (4970442007736825164676745199592899180999201) (1572197819669233135217364674878834126562500) := rfl
  have hInt10 : (1572197819669233135217364674878834126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6288791278676932540869458699515336506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4970442007736825164676745199592899180999201 : Int) * 1 * (6288791278676932540869458699515336506250000 : Int) = (4970442007736825164676745199592899180999201 : Int) * 1572197819669233135217364674878834126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P03LogArgument / pow2z q11EdgeS001G032082P03LogK) = N3.frac (4970442007736825164676745199592899180999201) (6288791278676932540869458699515336506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6288791278676932540869458699515336506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (869015767978 : Int) * 6288791278676932540869458699515336506250000 ≤ (4970442007736825164676745199592899180999201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143074875075847653509300663545594802906976 rfl
  have hInt18 : (4970442007736825164676745199592899180999201 : Int) * 1099511627776 < ((869015767978 : Int)+1) * 6288791278676932540869458699515336506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6145716403601084887360158035969741703343023 rfl
  have hBridge19 : (rdn (q11EdgeS001G032082P03LogArgument / pow2z q11EdgeS001G032082P03LogK)) = N3.frac (869015767978) 1099511627776 := root129_rdn_cert (869015767978 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G032082P03LogDown = N3.frac (434507883989) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (869015767978 : Int) * 549755813888 = (434507883989 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G032082P03LogArgument / pow2z q11EdgeS001G032082P03LogK)) = q11EdgeS001G032082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G032082P03LogUp_exact : rup (q11EdgeS001G032082P03LogArgument / pow2z q11EdgeS001G032082P03LogK) = q11EdgeS001G032082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G032082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G032082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G032082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P03LogArgument = N3.frac (4970442007736825164676745199592899180999201) (1572197819669233135217364674878834126562500) := rfl
  have hInt10 : (1572197819669233135217364674878834126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6288791278676932540869458699515336506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4970442007736825164676745199592899180999201 : Int) * 1 * (6288791278676932540869458699515336506250000 : Int) = (4970442007736825164676745199592899180999201 : Int) * 1572197819669233135217364674878834126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P03LogArgument / pow2z q11EdgeS001G032082P03LogK) = N3.frac (4970442007736825164676745199592899180999201) (6288791278676932540869458699515336506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6288791278676932540869458699515336506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((869015767979 : Int)-1) * 6288791278676932540869458699515336506250000 < (4970442007736825164676745199592899180999201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143074875075847653509300663545594802906975 rfl
  have hInt18 : (4970442007736825164676745199592899180999201 : Int) * 1099511627776 ≤ (869015767979 : Int) * 6288791278676932540869458699515336506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6145716403601084887360158035969741703343024 rfl
  have hBridge19 : (rup (q11EdgeS001G032082P03LogArgument / pow2z q11EdgeS001G032082P03LogK)) = N3.frac (869015767979) 1099511627776 := root129_rup_cert (869015767979 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G032082P03LogUp = N3.frac (869015767979) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (869015767979 : Int) * 1099511627776 = (869015767979 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G032082P03LogArgument / pow2z q11EdgeS001G032082P03LogK)) = q11EdgeS001G032082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G032082P03LogY_exact : logCoordinate q11EdgeS001G032082P03LogDown = q11EdgeS001G032082P03LogY := by
  have hBridge1 : q11EdgeS001G032082P03LogDown = N3.frac (434507883989) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((434507883989 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-115247929899 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G032082P03LogDown - (1 : Rat)) = N3.frac (-115247929899) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((434507883989 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (984263697877 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G032082P03LogDown + (1 : Rat)) = N3.frac (984263697877) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-115247929899 : Int) * 549755813888 * (984263697877 : Int) = (-115247929899 : Int) * 549755813888 * (984263697877 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G032082P03LogDown - (1 : Rat)) / (q11EdgeS001G032082P03LogDown + (1 : Rat))) = N3.frac (-115247929899) (984263697877) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G032082P03LogDown = ((q11EdgeS001G032082P03LogDown - (1 : Rat)) / (q11EdgeS001G032082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G032082P03LogDown = N3.frac (-115247929899) (984263697877) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G032082P03LogY = N3.frac (-115247929899) (984263697877) := rfl
  have hInt23 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-115247929899 : Int) * 984263697877 = (-115247929899 : Int) * 984263697877 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G032082P03LogDown = q11EdgeS001G032082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G032082P03LogH0 : Rat := ((330044157393237527337058474707893268603285286766704521404774396755700259175094763069563849136120059840894948295486929106988 : Rat) / 328530280725506528940130908533080437838735225514462228991131935466135367209955299890002575881729811863586471329101773859865)
def q11EdgeS001G032082P03LogH1 : Rat := ((341936517111681845782656035841872577775316636273785069152459780262031465825251716158042333812877569 : Rat) / 1017357812443624738254074593047592344248127196709480733654989478992768344820249564599668447212187555)
def q11EdgeS001G032082P03LogH2 : Rat := ((70702911070303161537287150776462976005536194380873629644916929223015410528 : Rat) / 350049558852910458837627018120046105908566796844987177775086646934800460265)
def q11EdgeS001G032082P03LogH3 : Rat := ((10435097827910288755620259953536147453181121874695 : Rat) / 72266429070101009959433800953725025964946517143357)
def q11EdgeS001G032082P03LogH4 : Rat := ((10776064064657613040730228 : Rat) / 95908727668892127096405771)
def q11EdgeS001G032082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082P03LogP1 : Rat := ((13282085346004818150201 : Rat) / 968775026958506334307129)
def q11EdgeS001G032082P03LogP2 : Rat := ((176413791138555929880359081323663359396340401 : Rat) / 938525052858454674797841570827597739804500222641)
def q11EdgeS001G032082P03LogP3 : Rat := ((2343143030114568360008554292539454182888896030110995558741742570601 : Rat) / 909219633384183009967862384727392482879394277519447215000225056973507689)
def q11EdgeS001G032082P03LogP4 : Rat := ((31121825703878034730646389660180484985613328291626545289402928590787574147219631464840801 : Rat) / 880829274842965141345519128179733631383659910570978990177480068392007224952597025627418569014881)
def q11EdgeS001G032082P03LogP5 : Rat := ((413362745122394530097968096132806088225788931449929862032800546350987141503234005519808245855935614629771151001 : Rat) / 853325404481835140104236126059949189191520066271330464912031001210741213532351428285720976316181329515809016439225386649)
def q11EdgeS001G032082P03LogP6 : Rat := ((5490319259574481008438275370995855839815408172676791061907110962815429325015526714835910437378932953402838853642606821757779469501201 : Rat) / 826680341731268159803226943620655845122851469900432351336117300569935772441899598155095570356241831096081436080401552314913594440628388542120721)
theorem q11EdgeS001G032082P03LogH6_exact : hsum (q11EdgeS001G032082P03LogY ^ 2) 6 0 = q11EdgeS001G032082P03LogH6 := by
  have hBridge1 : q11EdgeS001G032082P03LogY = N3.frac (-115247929899) (984263697877) := rfl
  have hInt2 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115247929899 : Int) * (-115247929899 : Int) * (968775026958506334307129 : Int) = (13282085346004818150201 : Int) * 984263697877 * 984263697877 := rfl
  have hBridge6 : (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogY) = N3.frac (13282085346004818150201) (968775026958506334307129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P03LogY ^ 2) = (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogY) := pow_two q11EdgeS001G032082P03LogY
  have hBridge8 : (q11EdgeS001G032082P03LogY ^ 2) = N3.frac (13282085346004818150201) (968775026958506334307129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G032082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G032082P03LogH5_exact : hsum (q11EdgeS001G032082P03LogY ^ 2) 5 1 = q11EdgeS001G032082P03LogH5 := by
  have hBridge1 : q11EdgeS001G032082P03LogY = N3.frac (-115247929899) (984263697877) := rfl
  have hInt2 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115247929899 : Int) * (-115247929899 : Int) * (968775026958506334307129 : Int) = (13282085346004818150201 : Int) * 984263697877 * 984263697877 := rfl
  have hBridge6 : (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogY) = N3.frac (13282085346004818150201) (968775026958506334307129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P03LogY ^ 2) = (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogY) := pow_two q11EdgeS001G032082P03LogY
  have hBridge8 : (q11EdgeS001G032082P03LogY ^ 2) = N3.frac (13282085346004818150201) (968775026958506334307129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13282085346004818150201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 968775026958506334307129 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G032082P03LogY ^ 2) * q11EdgeS001G032082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082P03LogY ^ 2) * q11EdgeS001G032082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082P03LogY ^ 2) * q11EdgeS001G032082P03LogH6)) = q11EdgeS001G032082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P03LogY ^ 2) 5 0 q11EdgeS001G032082P03LogH6 q11EdgeS001G032082P03LogH5 q11EdgeS001G032082P03LogH6_exact hBridge32
theorem q11EdgeS001G032082P03LogH4_exact : hsum (q11EdgeS001G032082P03LogY ^ 2) 4 2 = q11EdgeS001G032082P03LogH4 := by
  have hBridge1 : q11EdgeS001G032082P03LogY = N3.frac (-115247929899) (984263697877) := rfl
  have hInt2 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115247929899 : Int) * (-115247929899 : Int) * (968775026958506334307129 : Int) = (13282085346004818150201 : Int) * 984263697877 * 984263697877 := rfl
  have hBridge6 : (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogY) = N3.frac (13282085346004818150201) (968775026958506334307129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P03LogY ^ 2) = (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogY) := pow_two q11EdgeS001G032082P03LogY
  have hBridge8 : (q11EdgeS001G032082P03LogY ^ 2) = N3.frac (13282085346004818150201) (968775026958506334307129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P03LogH4 = N3.frac (10776064064657613040730228) (95908727668892127096405771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10656525296543569677378419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13282085346004818150201 : Int) * (1 : Int) * (10656525296543569677378419 : Int) = (13282085346004818150201 : Int) * 968775026958506334307129 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G032082P03LogY ^ 2) * q11EdgeS001G032082P03LogH5) = N3.frac (13282085346004818150201) (10656525296543569677378419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10656525296543569677378419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95908727668892127096405771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10656525296543569677378419 + (13282085346004818150201 : Int) * 9) * (95908727668892127096405771 : Int) = (10776064064657613040730228 : Int) * 9 * 10656525296543569677378419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082P03LogY ^ 2) * q11EdgeS001G032082P03LogH5)) = N3.frac (10776064064657613040730228) (95908727668892127096405771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95908727668892127096405771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95908727668892127096405771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10776064064657613040730228 : Int) * 95908727668892127096405771 = (10776064064657613040730228 : Int) * 95908727668892127096405771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082P03LogY ^ 2) * q11EdgeS001G032082P03LogH5)) = q11EdgeS001G032082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P03LogY ^ 2) 4 1 q11EdgeS001G032082P03LogH5 q11EdgeS001G032082P03LogH4 q11EdgeS001G032082P03LogH5_exact hBridge32
theorem q11EdgeS001G032082P03LogH3_exact : hsum (q11EdgeS001G032082P03LogY ^ 2) 3 3 = q11EdgeS001G032082P03LogH3 := by
  have hBridge1 : q11EdgeS001G032082P03LogY = N3.frac (-115247929899) (984263697877) := rfl
  have hInt2 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115247929899 : Int) * (-115247929899 : Int) * (968775026958506334307129 : Int) = (13282085346004818150201 : Int) * 984263697877 * 984263697877 := rfl
  have hBridge6 : (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogY) = N3.frac (13282085346004818150201) (968775026958506334307129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P03LogY ^ 2) = (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogY) := pow_two q11EdgeS001G032082P03LogY
  have hBridge8 : (q11EdgeS001G032082P03LogY ^ 2) = N3.frac (13282085346004818150201) (968775026958506334307129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P03LogH3 = N3.frac (10435097827910288755620259953536147453181121874695) (72266429070101009959433800953725025964946517143357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P03LogH4 = N3.frac (10776064064657613040730228) (95908727668892127096405771) := rfl
  have hInt19 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95908727668892127096405771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10323775581443001422776257279103575137849502449051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13282085346004818150201 : Int) * (10776064064657613040730228 : Int) * (10323775581443001422776257279103575137849502449051 : Int) = (15903178066755333263428953490367473618802775092 : Int) * 968775026958506334307129 * 95908727668892127096405771 := rfl
  have hBridge23 : ((q11EdgeS001G032082P03LogY ^ 2) * q11EdgeS001G032082P03LogH4) = N3.frac (15903178066755333263428953490367473618802775092) (10323775581443001422776257279103575137849502449051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10323775581443001422776257279103575137849502449051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72266429070101009959433800953725025964946517143357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10323775581443001422776257279103575137849502449051 + (15903178066755333263428953490367473618802775092 : Int) * 7) * (72266429070101009959433800953725025964946517143357 : Int) = (10435097827910288755620259953536147453181121874695 : Int) * 7 * 10323775581443001422776257279103575137849502449051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082P03LogY ^ 2) * q11EdgeS001G032082P03LogH4)) = N3.frac (10435097827910288755620259953536147453181121874695) (72266429070101009959433800953725025964946517143357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72266429070101009959433800953725025964946517143357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72266429070101009959433800953725025964946517143357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10435097827910288755620259953536147453181121874695 : Int) * 72266429070101009959433800953725025964946517143357 = (10435097827910288755620259953536147453181121874695 : Int) * 72266429070101009959433800953725025964946517143357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082P03LogY ^ 2) * q11EdgeS001G032082P03LogH4)) = q11EdgeS001G032082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P03LogY ^ 2) 3 2 q11EdgeS001G032082P03LogH4 q11EdgeS001G032082P03LogH3 q11EdgeS001G032082P03LogH4_exact hBridge32
theorem q11EdgeS001G032082P03LogH2_exact : hsum (q11EdgeS001G032082P03LogY ^ 2) 2 4 = q11EdgeS001G032082P03LogH2 := by
  have hBridge1 : q11EdgeS001G032082P03LogY = N3.frac (-115247929899) (984263697877) := rfl
  have hInt2 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115247929899 : Int) * (-115247929899 : Int) * (968775026958506334307129 : Int) = (13282085346004818150201 : Int) * 984263697877 * 984263697877 := rfl
  have hBridge6 : (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogY) = N3.frac (13282085346004818150201) (968775026958506334307129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P03LogY ^ 2) = (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogY) := pow_two q11EdgeS001G032082P03LogY
  have hBridge8 : (q11EdgeS001G032082P03LogY ^ 2) = N3.frac (13282085346004818150201) (968775026958506334307129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P03LogH2 = N3.frac (70702911070303161537287150776462976005536194380873629644916929223015410528) (350049558852910458837627018120046105908566796844987177775086646934800460265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P03LogH3 = N3.frac (10435097827910288755620259953536147453181121874695) (72266429070101009959433800953725025964946517143357) := rfl
  have hInt19 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72266429070101009959433800953725025964946517143357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70009911770582091767525403624009221181713359368997435555017329386960092053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13282085346004818150201 : Int) * (10435097827910288755620259953536147453181121874695 : Int) * (70009911770582091767525403624009221181713359368997435555017329386960092053 : Int) = (138599859944213953952349430490750964764567002375238817979919967211063695 : Int) * 968775026958506334307129 * 72266429070101009959433800953725025964946517143357 := rfl
  have hBridge23 : ((q11EdgeS001G032082P03LogY ^ 2) * q11EdgeS001G032082P03LogH3) = N3.frac (138599859944213953952349430490750964764567002375238817979919967211063695) (70009911770582091767525403624009221181713359368997435555017329386960092053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70009911770582091767525403624009221181713359368997435555017329386960092053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (350049558852910458837627018120046105908566796844987177775086646934800460265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70009911770582091767525403624009221181713359368997435555017329386960092053 + (138599859944213953952349430490750964764567002375238817979919967211063695 : Int) * 5) * (350049558852910458837627018120046105908566796844987177775086646934800460265 : Int) = (70702911070303161537287150776462976005536194380873629644916929223015410528 : Int) * 5 * 70009911770582091767525403624009221181713359368997435555017329386960092053 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082P03LogY ^ 2) * q11EdgeS001G032082P03LogH3)) = N3.frac (70702911070303161537287150776462976005536194380873629644916929223015410528) (350049558852910458837627018120046105908566796844987177775086646934800460265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (350049558852910458837627018120046105908566796844987177775086646934800460265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (350049558852910458837627018120046105908566796844987177775086646934800460265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70702911070303161537287150776462976005536194380873629644916929223015410528 : Int) * 350049558852910458837627018120046105908566796844987177775086646934800460265 = (70702911070303161537287150776462976005536194380873629644916929223015410528 : Int) * 350049558852910458837627018120046105908566796844987177775086646934800460265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082P03LogY ^ 2) * q11EdgeS001G032082P03LogH3)) = q11EdgeS001G032082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P03LogY ^ 2) 2 3 q11EdgeS001G032082P03LogH3 q11EdgeS001G032082P03LogH2 q11EdgeS001G032082P03LogH3_exact hBridge32
theorem q11EdgeS001G032082P03LogH1_exact : hsum (q11EdgeS001G032082P03LogY ^ 2) 1 5 = q11EdgeS001G032082P03LogH1 := by
  have hBridge1 : q11EdgeS001G032082P03LogY = N3.frac (-115247929899) (984263697877) := rfl
  have hInt2 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115247929899 : Int) * (-115247929899 : Int) * (968775026958506334307129 : Int) = (13282085346004818150201 : Int) * 984263697877 * 984263697877 := rfl
  have hBridge6 : (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogY) = N3.frac (13282085346004818150201) (968775026958506334307129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P03LogY ^ 2) = (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogY) := pow_two q11EdgeS001G032082P03LogY
  have hBridge8 : (q11EdgeS001G032082P03LogY ^ 2) = N3.frac (13282085346004818150201) (968775026958506334307129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P03LogH1 = N3.frac (341936517111681845782656035841872577775316636273785069152459780262031465825251716158042333812877569) (1017357812443624738254074593047592344248127196709480733654989478992768344820249564599668447212187555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P03LogH2 = N3.frac (70702911070303161537287150776462976005536194380873629644916929223015410528) (350049558852910458837627018120046105908566796844987177775086646934800460265) := rfl
  have hInt19 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (350049558852910458837627018120046105908566796844987177775086646934800460265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (339119270814541579418024864349197448082709065569826911218329826330922781606749854866556149070729185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13282085346004818150201 : Int) * (70702911070303161537287150776462976005536194380873629644916929223015410528 : Int) * (339119270814541579418024864349197448082709065569826911218329826330922781606749854866556149070729185 : Int) = (939082099046755454877057164225043230869190234652719311376651310369561406167287097162061580716128 : Int) * 968775026958506334307129 * 350049558852910458837627018120046105908566796844987177775086646934800460265 := rfl
  have hBridge23 : ((q11EdgeS001G032082P03LogY ^ 2) * q11EdgeS001G032082P03LogH2) = N3.frac (939082099046755454877057164225043230869190234652719311376651310369561406167287097162061580716128) (339119270814541579418024864349197448082709065569826911218329826330922781606749854866556149070729185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (339119270814541579418024864349197448082709065569826911218329826330922781606749854866556149070729185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1017357812443624738254074593047592344248127196709480733654989478992768344820249564599668447212187555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 339119270814541579418024864349197448082709065569826911218329826330922781606749854866556149070729185 + (939082099046755454877057164225043230869190234652719311376651310369561406167287097162061580716128 : Int) * 3) * (1017357812443624738254074593047592344248127196709480733654989478992768344820249564599668447212187555 : Int) = (341936517111681845782656035841872577775316636273785069152459780262031465825251716158042333812877569 : Int) * 3 * 339119270814541579418024864349197448082709065569826911218329826330922781606749854866556149070729185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082P03LogY ^ 2) * q11EdgeS001G032082P03LogH2)) = N3.frac (341936517111681845782656035841872577775316636273785069152459780262031465825251716158042333812877569) (1017357812443624738254074593047592344248127196709480733654989478992768344820249564599668447212187555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1017357812443624738254074593047592344248127196709480733654989478992768344820249564599668447212187555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1017357812443624738254074593047592344248127196709480733654989478992768344820249564599668447212187555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (341936517111681845782656035841872577775316636273785069152459780262031465825251716158042333812877569 : Int) * 1017357812443624738254074593047592344248127196709480733654989478992768344820249564599668447212187555 = (341936517111681845782656035841872577775316636273785069152459780262031465825251716158042333812877569 : Int) * 1017357812443624738254074593047592344248127196709480733654989478992768344820249564599668447212187555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082P03LogY ^ 2) * q11EdgeS001G032082P03LogH2)) = q11EdgeS001G032082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P03LogY ^ 2) 1 4 q11EdgeS001G032082P03LogH2 q11EdgeS001G032082P03LogH1 q11EdgeS001G032082P03LogH2_exact hBridge32
theorem q11EdgeS001G032082P03LogH0_exact : hsum (q11EdgeS001G032082P03LogY ^ 2) 0 6 = q11EdgeS001G032082P03LogH0 := by
  have hBridge1 : q11EdgeS001G032082P03LogY = N3.frac (-115247929899) (984263697877) := rfl
  have hInt2 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115247929899 : Int) * (-115247929899 : Int) * (968775026958506334307129 : Int) = (13282085346004818150201 : Int) * 984263697877 * 984263697877 := rfl
  have hBridge6 : (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogY) = N3.frac (13282085346004818150201) (968775026958506334307129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P03LogY ^ 2) = (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogY) := pow_two q11EdgeS001G032082P03LogY
  have hBridge8 : (q11EdgeS001G032082P03LogY ^ 2) = N3.frac (13282085346004818150201) (968775026958506334307129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P03LogH0 = N3.frac (330044157393237527337058474707893268603285286766704521404774396755700259175094763069563849136120059840894948295486929106988) (328530280725506528940130908533080437838735225514462228991131935466135367209955299890002575881729811863586471329101773859865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P03LogH1 = N3.frac (341936517111681845782656035841872577775316636273785069152459780262031465825251716158042333812877569) (1017357812443624738254074593047592344248127196709480733654989478992768344820249564599668447212187555) := rfl
  have hInt19 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1017357812443624738254074593047592344248127196709480733654989478992768344820249564599668447212187555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (328530280725506528940130908533080437838735225514462228991131935466135367209955299890002575881729811863586471329101773859865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13282085346004818150201 : Int) * (341936517111681845782656035841872577775316636273785069152459780262031465825251716158042333812877569 : Int) * (328530280725506528940130908533080437838735225514462228991131935466135367209955299890002575881729811863586471329101773859865 : Int) = (1513876667730998396927566174812830764550061252242292413642461289564891965139463179561273254390247977308476966385155247123 : Int) * 968775026958506334307129 * 1017357812443624738254074593047592344248127196709480733654989478992768344820249564599668447212187555 := rfl
  have hBridge23 : ((q11EdgeS001G032082P03LogY ^ 2) * q11EdgeS001G032082P03LogH1) = N3.frac (1513876667730998396927566174812830764550061252242292413642461289564891965139463179561273254390247977308476966385155247123) (328530280725506528940130908533080437838735225514462228991131935466135367209955299890002575881729811863586471329101773859865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (328530280725506528940130908533080437838735225514462228991131935466135367209955299890002575881729811863586471329101773859865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (328530280725506528940130908533080437838735225514462228991131935466135367209955299890002575881729811863586471329101773859865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 328530280725506528940130908533080437838735225514462228991131935466135367209955299890002575881729811863586471329101773859865 + (1513876667730998396927566174812830764550061252242292413642461289564891965139463179561273254390247977308476966385155247123 : Int) * 1) * (328530280725506528940130908533080437838735225514462228991131935466135367209955299890002575881729811863586471329101773859865 : Int) = (330044157393237527337058474707893268603285286766704521404774396755700259175094763069563849136120059840894948295486929106988 : Int) * 1 * 328530280725506528940130908533080437838735225514462228991131935466135367209955299890002575881729811863586471329101773859865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082P03LogY ^ 2) * q11EdgeS001G032082P03LogH1)) = N3.frac (330044157393237527337058474707893268603285286766704521404774396755700259175094763069563849136120059840894948295486929106988) (328530280725506528940130908533080437838735225514462228991131935466135367209955299890002575881729811863586471329101773859865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (328530280725506528940130908533080437838735225514462228991131935466135367209955299890002575881729811863586471329101773859865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (328530280725506528940130908533080437838735225514462228991131935466135367209955299890002575881729811863586471329101773859865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (330044157393237527337058474707893268603285286766704521404774396755700259175094763069563849136120059840894948295486929106988 : Int) * 328530280725506528940130908533080437838735225514462228991131935466135367209955299890002575881729811863586471329101773859865 = (330044157393237527337058474707893268603285286766704521404774396755700259175094763069563849136120059840894948295486929106988 : Int) * 328530280725506528940130908533080437838735225514462228991131935466135367209955299890002575881729811863586471329101773859865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082P03LogY ^ 2) * q11EdgeS001G032082P03LogH1)) = q11EdgeS001G032082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P03LogY ^ 2) 0 5 q11EdgeS001G032082P03LogH1 q11EdgeS001G032082P03LogH0 q11EdgeS001G032082P03LogH1_exact hBridge32
theorem q11EdgeS001G032082P03LogP0_exact : (q11EdgeS001G032082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G032082P03LogP0 := by
  have hBridge1 : q11EdgeS001G032082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G032082P03LogP1_exact : (q11EdgeS001G032082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G032082P03LogP1 := by
  have hBridge1 : q11EdgeS001G032082P03LogP1 = N3.frac (13282085346004818150201) (968775026958506334307129) := rfl
  have hBridge2 : q11EdgeS001G032082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082P03LogY = N3.frac (-115247929899) (984263697877) := rfl
  have hInt4 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115247929899 : Int) * (-115247929899 : Int) * (968775026958506334307129 : Int) = (13282085346004818150201 : Int) * 984263697877 * 984263697877 := rfl
  have hBridge8 : (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogY) = N3.frac (13282085346004818150201) (968775026958506334307129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P03LogY ^ 2) = (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogY) := pow_two q11EdgeS001G032082P03LogY
  have hBridge10 : (q11EdgeS001G032082P03LogY ^ 2) = N3.frac (13282085346004818150201) (968775026958506334307129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13282085346004818150201 : Int) * (968775026958506334307129 : Int) = (13282085346004818150201 : Int) * 1 * 968775026958506334307129 := rfl
  have hBridge15 : (q11EdgeS001G032082P03LogP0 * (q11EdgeS001G032082P03LogY ^ 2)) = N3.frac (13282085346004818150201) (968775026958506334307129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13282085346004818150201 : Int) * 968775026958506334307129 = (13282085346004818150201 : Int) * 968775026958506334307129 := rfl
  have hBridge19 : (q11EdgeS001G032082P03LogP0 * (q11EdgeS001G032082P03LogY ^ 2)) = q11EdgeS001G032082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P03LogY ^ 2) 0 q11EdgeS001G032082P03LogP0 q11EdgeS001G032082P03LogP1 q11EdgeS001G032082P03LogP0_exact hBridge19
theorem q11EdgeS001G032082P03LogP2_exact : (q11EdgeS001G032082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G032082P03LogP2 := by
  have hBridge1 : q11EdgeS001G032082P03LogP2 = N3.frac (176413791138555929880359081323663359396340401) (938525052858454674797841570827597739804500222641) := rfl
  have hBridge2 : q11EdgeS001G032082P03LogP1 = N3.frac (13282085346004818150201) (968775026958506334307129) := rfl
  have hBridge3 : q11EdgeS001G032082P03LogY = N3.frac (-115247929899) (984263697877) := rfl
  have hInt4 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115247929899 : Int) * (-115247929899 : Int) * (968775026958506334307129 : Int) = (13282085346004818150201 : Int) * 984263697877 * 984263697877 := rfl
  have hBridge8 : (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogY) = N3.frac (13282085346004818150201) (968775026958506334307129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P03LogY ^ 2) = (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogY) := pow_two q11EdgeS001G032082P03LogY
  have hBridge10 : (q11EdgeS001G032082P03LogY ^ 2) = N3.frac (13282085346004818150201) (968775026958506334307129) := hBridge9.trans hBridge8
  have hInt11 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (938525052858454674797841570827597739804500222641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13282085346004818150201 : Int) * (13282085346004818150201 : Int) * (938525052858454674797841570827597739804500222641 : Int) = (176413791138555929880359081323663359396340401 : Int) * 968775026958506334307129 * 968775026958506334307129 := rfl
  have hBridge15 : (q11EdgeS001G032082P03LogP1 * (q11EdgeS001G032082P03LogY ^ 2)) = N3.frac (176413791138555929880359081323663359396340401) (938525052858454674797841570827597739804500222641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (938525052858454674797841570827597739804500222641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (938525052858454674797841570827597739804500222641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (176413791138555929880359081323663359396340401 : Int) * 938525052858454674797841570827597739804500222641 = (176413791138555929880359081323663359396340401 : Int) * 938525052858454674797841570827597739804500222641 := rfl
  have hBridge19 : (q11EdgeS001G032082P03LogP1 * (q11EdgeS001G032082P03LogY ^ 2)) = q11EdgeS001G032082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P03LogY ^ 2) 1 q11EdgeS001G032082P03LogP1 q11EdgeS001G032082P03LogP2 q11EdgeS001G032082P03LogP1_exact hBridge19
theorem q11EdgeS001G032082P03LogP3_exact : (q11EdgeS001G032082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G032082P03LogP3 := by
  have hBridge1 : q11EdgeS001G032082P03LogP3 = N3.frac (2343143030114568360008554292539454182888896030110995558741742570601) (909219633384183009967862384727392482879394277519447215000225056973507689) := rfl
  have hBridge2 : q11EdgeS001G032082P03LogP2 = N3.frac (176413791138555929880359081323663359396340401) (938525052858454674797841570827597739804500222641) := rfl
  have hBridge3 : q11EdgeS001G032082P03LogY = N3.frac (-115247929899) (984263697877) := rfl
  have hInt4 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115247929899 : Int) * (-115247929899 : Int) * (968775026958506334307129 : Int) = (13282085346004818150201 : Int) * 984263697877 * 984263697877 := rfl
  have hBridge8 : (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogY) = N3.frac (13282085346004818150201) (968775026958506334307129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P03LogY ^ 2) = (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogY) := pow_two q11EdgeS001G032082P03LogY
  have hBridge10 : (q11EdgeS001G032082P03LogY ^ 2) = N3.frac (13282085346004818150201) (968775026958506334307129) := hBridge9.trans hBridge8
  have hInt11 : (938525052858454674797841570827597739804500222641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (909219633384183009967862384727392482879394277519447215000225056973507689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (176413791138555929880359081323663359396340401 : Int) * (13282085346004818150201 : Int) * (909219633384183009967862384727392482879394277519447215000225056973507689 : Int) = (2343143030114568360008554292539454182888896030110995558741742570601 : Int) * 938525052858454674797841570827597739804500222641 * 968775026958506334307129 := rfl
  have hBridge15 : (q11EdgeS001G032082P03LogP2 * (q11EdgeS001G032082P03LogY ^ 2)) = N3.frac (2343143030114568360008554292539454182888896030110995558741742570601) (909219633384183009967862384727392482879394277519447215000225056973507689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (909219633384183009967862384727392482879394277519447215000225056973507689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (909219633384183009967862384727392482879394277519447215000225056973507689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2343143030114568360008554292539454182888896030110995558741742570601 : Int) * 909219633384183009967862384727392482879394277519447215000225056973507689 = (2343143030114568360008554292539454182888896030110995558741742570601 : Int) * 909219633384183009967862384727392482879394277519447215000225056973507689 := rfl
  have hBridge19 : (q11EdgeS001G032082P03LogP2 * (q11EdgeS001G032082P03LogY ^ 2)) = q11EdgeS001G032082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P03LogY ^ 2) 2 q11EdgeS001G032082P03LogP2 q11EdgeS001G032082P03LogP3 q11EdgeS001G032082P03LogP2_exact hBridge19
theorem q11EdgeS001G032082P03LogP4_exact : (q11EdgeS001G032082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G032082P03LogP4 := by
  have hBridge1 : q11EdgeS001G032082P03LogP4 = N3.frac (31121825703878034730646389660180484985613328291626545289402928590787574147219631464840801) (880829274842965141345519128179733631383659910570978990177480068392007224952597025627418569014881) := rfl
  have hBridge2 : q11EdgeS001G032082P03LogP3 = N3.frac (2343143030114568360008554292539454182888896030110995558741742570601) (909219633384183009967862384727392482879394277519447215000225056973507689) := rfl
  have hBridge3 : q11EdgeS001G032082P03LogY = N3.frac (-115247929899) (984263697877) := rfl
  have hInt4 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115247929899 : Int) * (-115247929899 : Int) * (968775026958506334307129 : Int) = (13282085346004818150201 : Int) * 984263697877 * 984263697877 := rfl
  have hBridge8 : (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogY) = N3.frac (13282085346004818150201) (968775026958506334307129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P03LogY ^ 2) = (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogY) := pow_two q11EdgeS001G032082P03LogY
  have hBridge10 : (q11EdgeS001G032082P03LogY ^ 2) = N3.frac (13282085346004818150201) (968775026958506334307129) := hBridge9.trans hBridge8
  have hInt11 : (909219633384183009967862384727392482879394277519447215000225056973507689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (880829274842965141345519128179733631383659910570978990177480068392007224952597025627418569014881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2343143030114568360008554292539454182888896030110995558741742570601 : Int) * (13282085346004818150201 : Int) * (880829274842965141345519128179733631383659910570978990177480068392007224952597025627418569014881 : Int) = (31121825703878034730646389660180484985613328291626545289402928590787574147219631464840801 : Int) * 909219633384183009967862384727392482879394277519447215000225056973507689 * 968775026958506334307129 := rfl
  have hBridge15 : (q11EdgeS001G032082P03LogP3 * (q11EdgeS001G032082P03LogY ^ 2)) = N3.frac (31121825703878034730646389660180484985613328291626545289402928590787574147219631464840801) (880829274842965141345519128179733631383659910570978990177480068392007224952597025627418569014881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (880829274842965141345519128179733631383659910570978990177480068392007224952597025627418569014881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (880829274842965141345519128179733631383659910570978990177480068392007224952597025627418569014881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31121825703878034730646389660180484985613328291626545289402928590787574147219631464840801 : Int) * 880829274842965141345519128179733631383659910570978990177480068392007224952597025627418569014881 = (31121825703878034730646389660180484985613328291626545289402928590787574147219631464840801 : Int) * 880829274842965141345519128179733631383659910570978990177480068392007224952597025627418569014881 := rfl
  have hBridge19 : (q11EdgeS001G032082P03LogP3 * (q11EdgeS001G032082P03LogY ^ 2)) = q11EdgeS001G032082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P03LogY ^ 2) 3 q11EdgeS001G032082P03LogP3 q11EdgeS001G032082P03LogP4 q11EdgeS001G032082P03LogP3_exact hBridge19
theorem q11EdgeS001G032082P03LogP5_exact : (q11EdgeS001G032082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G032082P03LogP5 := by
  have hBridge1 : q11EdgeS001G032082P03LogP5 = N3.frac (413362745122394530097968096132806088225788931449929862032800546350987141503234005519808245855935614629771151001) (853325404481835140104236126059949189191520066271330464912031001210741213532351428285720976316181329515809016439225386649) := rfl
  have hBridge2 : q11EdgeS001G032082P03LogP4 = N3.frac (31121825703878034730646389660180484985613328291626545289402928590787574147219631464840801) (880829274842965141345519128179733631383659910570978990177480068392007224952597025627418569014881) := rfl
  have hBridge3 : q11EdgeS001G032082P03LogY = N3.frac (-115247929899) (984263697877) := rfl
  have hInt4 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115247929899 : Int) * (-115247929899 : Int) * (968775026958506334307129 : Int) = (13282085346004818150201 : Int) * 984263697877 * 984263697877 := rfl
  have hBridge8 : (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogY) = N3.frac (13282085346004818150201) (968775026958506334307129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P03LogY ^ 2) = (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogY) := pow_two q11EdgeS001G032082P03LogY
  have hBridge10 : (q11EdgeS001G032082P03LogY ^ 2) = N3.frac (13282085346004818150201) (968775026958506334307129) := hBridge9.trans hBridge8
  have hInt11 : (880829274842965141345519128179733631383659910570978990177480068392007224952597025627418569014881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (853325404481835140104236126059949189191520066271330464912031001210741213532351428285720976316181329515809016439225386649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31121825703878034730646389660180484985613328291626545289402928590787574147219631464840801 : Int) * (13282085346004818150201 : Int) * (853325404481835140104236126059949189191520066271330464912031001210741213532351428285720976316181329515809016439225386649 : Int) = (413362745122394530097968096132806088225788931449929862032800546350987141503234005519808245855935614629771151001 : Int) * 880829274842965141345519128179733631383659910570978990177480068392007224952597025627418569014881 * 968775026958506334307129 := rfl
  have hBridge15 : (q11EdgeS001G032082P03LogP4 * (q11EdgeS001G032082P03LogY ^ 2)) = N3.frac (413362745122394530097968096132806088225788931449929862032800546350987141503234005519808245855935614629771151001) (853325404481835140104236126059949189191520066271330464912031001210741213532351428285720976316181329515809016439225386649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (853325404481835140104236126059949189191520066271330464912031001210741213532351428285720976316181329515809016439225386649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (853325404481835140104236126059949189191520066271330464912031001210741213532351428285720976316181329515809016439225386649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (413362745122394530097968096132806088225788931449929862032800546350987141503234005519808245855935614629771151001 : Int) * 853325404481835140104236126059949189191520066271330464912031001210741213532351428285720976316181329515809016439225386649 = (413362745122394530097968096132806088225788931449929862032800546350987141503234005519808245855935614629771151001 : Int) * 853325404481835140104236126059949189191520066271330464912031001210741213532351428285720976316181329515809016439225386649 := rfl
  have hBridge19 : (q11EdgeS001G032082P03LogP4 * (q11EdgeS001G032082P03LogY ^ 2)) = q11EdgeS001G032082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P03LogY ^ 2) 4 q11EdgeS001G032082P03LogP4 q11EdgeS001G032082P03LogP5 q11EdgeS001G032082P03LogP4_exact hBridge19
theorem q11EdgeS001G032082P03LogP6_exact : (q11EdgeS001G032082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G032082P03LogP6 := by
  have hBridge1 : q11EdgeS001G032082P03LogP6 = N3.frac (5490319259574481008438275370995855839815408172676791061907110962815429325015526714835910437378932953402838853642606821757779469501201) (826680341731268159803226943620655845122851469900432351336117300569935772441899598155095570356241831096081436080401552314913594440628388542120721) := rfl
  have hBridge2 : q11EdgeS001G032082P03LogP5 = N3.frac (413362745122394530097968096132806088225788931449929862032800546350987141503234005519808245855935614629771151001) (853325404481835140104236126059949189191520066271330464912031001210741213532351428285720976316181329515809016439225386649) := rfl
  have hBridge3 : q11EdgeS001G032082P03LogY = N3.frac (-115247929899) (984263697877) := rfl
  have hInt4 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115247929899 : Int) * (-115247929899 : Int) * (968775026958506334307129 : Int) = (13282085346004818150201 : Int) * 984263697877 * 984263697877 := rfl
  have hBridge8 : (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogY) = N3.frac (13282085346004818150201) (968775026958506334307129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P03LogY ^ 2) = (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogY) := pow_two q11EdgeS001G032082P03LogY
  have hBridge10 : (q11EdgeS001G032082P03LogY ^ 2) = N3.frac (13282085346004818150201) (968775026958506334307129) := hBridge9.trans hBridge8
  have hInt11 : (853325404481835140104236126059949189191520066271330464912031001210741213532351428285720976316181329515809016439225386649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (826680341731268159803226943620655845122851469900432351336117300569935772441899598155095570356241831096081436080401552314913594440628388542120721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (413362745122394530097968096132806088225788931449929862032800546350987141503234005519808245855935614629771151001 : Int) * (13282085346004818150201 : Int) * (826680341731268159803226943620655845122851469900432351336117300569935772441899598155095570356241831096081436080401552314913594440628388542120721 : Int) = (5490319259574481008438275370995855839815408172676791061907110962815429325015526714835910437378932953402838853642606821757779469501201 : Int) * 853325404481835140104236126059949189191520066271330464912031001210741213532351428285720976316181329515809016439225386649 * 968775026958506334307129 := rfl
  have hBridge15 : (q11EdgeS001G032082P03LogP5 * (q11EdgeS001G032082P03LogY ^ 2)) = N3.frac (5490319259574481008438275370995855839815408172676791061907110962815429325015526714835910437378932953402838853642606821757779469501201) (826680341731268159803226943620655845122851469900432351336117300569935772441899598155095570356241831096081436080401552314913594440628388542120721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (826680341731268159803226943620655845122851469900432351336117300569935772441899598155095570356241831096081436080401552314913594440628388542120721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (826680341731268159803226943620655845122851469900432351336117300569935772441899598155095570356241831096081436080401552314913594440628388542120721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5490319259574481008438275370995855839815408172676791061907110962815429325015526714835910437378932953402838853642606821757779469501201 : Int) * 826680341731268159803226943620655845122851469900432351336117300569935772441899598155095570356241831096081436080401552314913594440628388542120721 = (5490319259574481008438275370995855839815408172676791061907110962815429325015526714835910437378932953402838853642606821757779469501201 : Int) * 826680341731268159803226943620655845122851469900432351336117300569935772441899598155095570356241831096081436080401552314913594440628388542120721 := rfl
  have hBridge19 : (q11EdgeS001G032082P03LogP5 * (q11EdgeS001G032082P03LogY ^ 2)) = q11EdgeS001G032082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P03LogY ^ 2) 5 q11EdgeS001G032082P03LogP5 q11EdgeS001G032082P03LogP6 q11EdgeS001G032082P03LogP5_exact hBridge19
def q11EdgeS001G032082P03LogPositive : QI := ⟨((1265575537155 : Rat) / 1099511627776), ((1265575537161 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G032082P03LogPositive_exact : logPos q11EdgeS001G032082P03LogArgument q11EdgeS001G032082P03LogK = q11EdgeS001G032082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G032082P03LogArgument q11EdgeS001G032082P03LogK q11EdgeS001G032082P03LogDown q11EdgeS001G032082P03LogUp q11EdgeS001G032082P03LogY q11EdgeS001G032082P03LogH0 q11EdgeS001G032082P03LogP6 q11EdgeS001G032082P03LogPositive
    q11EdgeS001G032082P03LogDown_exact q11EdgeS001G032082P03LogUp_exact q11EdgeS001G032082P03LogY_exact q11EdgeS001G032082P03LogH0_exact q11EdgeS001G032082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P03LogDown = N3.frac (434507883989) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G032082P03LogUp = N3.frac (869015767979) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G032082P03LogY = N3.frac (-115247929899) (984263697877) := rfl
  have hBridge7 : q11EdgeS001G032082P03LogH0 = N3.frac (330044157393237527337058474707893268603285286766704521404774396755700259175094763069563849136120059840894948295486929106988) (328530280725506528940130908533080437838735225514462228991131935466135367209955299890002575881729811863586471329101773859865) := rfl
  have hBridge8 : q11EdgeS001G032082P03LogP6 = N3.frac (5490319259574481008438275370995855839815408172676791061907110962815429325015526714835910437378932953402838853642606821757779469501201) (826680341731268159803226943620655845122851469900432351336117300569935772441899598155095570356241831096081436080401552314913594440628388542120721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (434507883989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434507883988 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G032082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (984263697877 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 984263697876 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-115247929899 : Int) * 1 < (0 : Int) * 984263697877 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115247929898 rfl
  have hBridge16 : q11EdgeS001G032082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G032082P03LogY) = N3.frac (115247929899) (984263697877) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-115247929899) (984263697877))
  have hInt18 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (328530280725506528940130908533080437838735225514462228991131935466135367209955299890002575881729811863586471329101773859865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (323360428971455954568519965577233405329043766853564113249855473841886522236323895717608426680406678428245124953931550984190940496006605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-115247929899 : Int) * (330044157393237527337058474707893268603285286766704521404774396755700259175094763069563849136120059840894948295486929106988 : Int) * (323360428971455954568519965577233405329043766853564113249855473841886522236323895717608426680406678428245124953931550984190940496006605 : Int) = (-38036905914830361127197411237999147921965400370387275050103784681210956498067452820923108545744176365391146094581507143792935695034212 : Int) * 984263697877 * 328530280725506528940130908533080437838735225514462228991131935466135367209955299890002575881729811863586471329101773859865 := rfl
  have hBridge22 : (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogH0) = N3.frac (-38036905914830361127197411237999147921965400370387275050103784681210956498067452820923108545744176365391146094581507143792935695034212) (323360428971455954568519965577233405329043766853564113249855473841886522236323895717608426680406678428245124953931550984190940496006605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (323360428971455954568519965577233405329043766853564113249855473841886522236323895717608426680406678428245124953931550984190940496006605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (323360428971455954568519965577233405329043766853564113249855473841886522236323895717608426680406678428245124953931550984190940496006605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-38036905914830361127197411237999147921965400370387275050103784681210956498067452820923108545744176365391146094581507143792935695034212 : Int) * (323360428971455954568519965577233405329043766853564113249855473841886522236323895717608426680406678428245124953931550984190940496006605 : Int) = (-76073811829660722254394822475998295843930800740774550100207569362421912996134905641846217091488352730782292189163014287585871390068424 : Int) * 1 * 323360428971455954568519965577233405329043766853564113249855473841886522236323895717608426680406678428245124953931550984190940496006605 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogH0)) = N3.frac (-76073811829660722254394822475998295843930800740774550100207569362421912996134905641846217091488352730782292189163014287585871390068424) (323360428971455954568519965577233405329043766853564113249855473841886522236323895717608426680406678428245124953931550984190940496006605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (826680341731268159803226943620655845122851469900432351336117300569935772441899598155095570356241831096081436080401552314913594440628388542120721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (813671450114640039164633120205507317240592383118824507127168876006400063036048488614494693049177006903102762360828640568527924079870767034051277823205409317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (115247929899 : Int) * (5490319259574481008438275370995855839815408172676791061907110962815429325015526714835910437378932953402838853642606821757779469501201 : Int) * (813671450114640039164633120205507317240592383118824507127168876006400063036048488614494693049177006903102762360828640568527924079870767034051277823205409317 : Int) = (632747929150569371829801187424988611646555934184726503486940493492166994524978309917970769374889694313191405712196671793559756258975821344308699 : Int) * 984263697877 * 826680341731268159803226943620655845122851469900432351336117300569935772441899598155095570356241831096081436080401552314913594440628388542120721 := rfl
  have hBridge32 : ((-q11EdgeS001G032082P03LogY) * q11EdgeS001G032082P03LogP6) = N3.frac (632747929150569371829801187424988611646555934184726503486940493492166994524978309917970769374889694313191405712196671793559756258975821344308699) (813671450114640039164633120205507317240592383118824507127168876006400063036048488614494693049177006903102762360828640568527924079870767034051277823205409317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (984263697877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-115247929899 : Int) * (-115247929899 : Int) * (968775026958506334307129 : Int) = (13282085346004818150201 : Int) * 984263697877 * 984263697877 := rfl
  have hBridge37 : (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogY) = N3.frac (13282085346004818150201) (968775026958506334307129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G032082P03LogY ^ 2) = (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogY) := pow_two q11EdgeS001G032082P03LogY
  have hBridge39 : (q11EdgeS001G032082P03LogY ^ 2) = N3.frac (13282085346004818150201) (968775026958506334307129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 968775026958506334307129 - (13282085346004818150201 : Int) * 1) * (968775026958506334307129 : Int) = (955492941612501516156928 : Int) * 1 * 968775026958506334307129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G032082P03LogY ^ 2)) = N3.frac (955492941612501516156928) (968775026958506334307129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (813671450114640039164633120205507317240592383118824507127168876006400063036048488614494693049177006903102762360828640568527924079870767034051277823205409317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (968775026958506334307129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (802515863581861839202101107077111049174402801341860157820249932830288300760971883419664014677422207248680480849537773113912213888062761784395476412131180544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (955492941612501516156928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (632747929150569371829801187424988611646555934184726503486940493492166994524978309917970769374889694313191405712196671793559756258975821344308699 : Int) * 968775026958506334307129 * (802515863581861839202101107077111049174402801341860157820249932830288300760971883419664014677422207248680480849537773113912213888062761784395476412131180544 : Int) = (632747929150569371829801187424988611646555934184726503486940493492166994524978309917970769374889694313191405712196671793559756258975821344308699 : Int) * 813671450114640039164633120205507317240592383118824507127168876006400063036048488614494693049177006903102762360828640568527924079870767034051277823205409317 * (955492941612501516156928 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G032082P03LogY) * q11EdgeS001G032082P03LogP6) / ((1 : Rat) - (q11EdgeS001G032082P03LogY ^ 2))) = N3.frac (632747929150569371829801187424988611646555934184726503486940493492166994524978309917970769374889694313191405712196671793559756258975821344308699) (802515863581861839202101107077111049174402801341860157820249932830288300760971883419664014677422207248680480849537773113912213888062761784395476412131180544) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (802515863581861839202101107077111049174402801341860157820249932830288300760971883419664014677422207248680480849537773113912213888062761784395476412131180544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (401257931790930919601050553538555524587201400670930078910124966415144150380485941709832007338711103624340240424768886556956106944031380892197738206065590272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (632747929150569371829801187424988611646555934184726503486940493492166994524978309917970769374889694313191405712196671793559756258975821344308699 : Int) * (401257931790930919601050553538555524587201400670930078910124966415144150380485941709832007338711103624340240424768886556956106944031380892197738206065590272 : Int) = (632747929150569371829801187424988611646555934184726503486940493492166994524978309917970769374889694313191405712196671793559756258975821344308699 : Int) * 1 * 802515863581861839202101107077111049174402801341860157820249932830288300760971883419664014677422207248680480849537773113912213888062761784395476412131180544 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G032082P03LogY) * q11EdgeS001G032082P03LogP6) / ((1 : Rat) - (q11EdgeS001G032082P03LogY ^ 2)))) = N3.frac (632747929150569371829801187424988611646555934184726503486940493492166994524978309917970769374889694313191405712196671793559756258975821344308699) (401257931790930919601050553538555524587201400670930078910124966415144150380485941709832007338711103624340240424768886556956106944031380892197738206065590272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G032082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G032082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G032082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G032082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((869015767979 : Int) * 549755813888 - (434507883989 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G032082P03LogUp - q11EdgeS001G032082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (869015767978 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (434507883989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (869015767978 : Int) = (1 : Int) * 1099511627776 * (434507883989 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G032082P03LogUp - q11EdgeS001G032082P03LogDown) / q11EdgeS001G032082P03LogDown) = N3.frac (1) (869015767978) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (323360428971455954568519965577233405329043766853564113249855473841886522236323895717608426680406678428245124953931550984190940496006605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (401257931790930919601050553538555524587201400670930078910124966415144150380485941709832007338711103624340240424768886556956106944031380892197738206065590272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (154484303739508404046404463112343876966072539258308080380398112069830497896487087558285322825403774895370992563536021324428101173452081643496129209335252254720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-76073811829660722254394822475998295843930800740774550100207569362421912996134905641846217091488352730782292189163014287585871390068424 : Int) * 401257931790930919601050553538555524587201400670930078910124966415144150380485941709832007338711103624340240424768886556956106944031380892197738206065590272 - (632747929150569371829801187424988611646555934184726503486940493492166994524978309917970769374889694313191405712196671793559756258975821344308699 : Int) * 323360428971455954568519965577233405329043766853564113249855473841886522236323895717608426680406678428245124953931550984190940496006605) * (154484303739508404046404463112343876966072539258308080380398112069830497896487087558285322825403774895370992563536021324428101173452081643496129209335252254720 : Int) = (-36343995122642827764992917404175112386130129775296538492768061108745154729397989898464122872956364595182294279422916140811172026381128682017304025833279669851 : Int) * 323360428971455954568519965577233405329043766853564113249855473841886522236323895717608426680406678428245124953931550984190940496006605 * 401257931790930919601050553538555524587201400670930078910124966415144150380485941709832007338711103624340240424768886556956106944031380892197738206065590272 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082P03LogY) * q11EdgeS001G032082P03LogP6) / ((1 : Rat) - (q11EdgeS001G032082P03LogY ^ 2))))) = N3.frac (-36343995122642827764992917404175112386130129775296538492768061108745154729397989898464122872956364595182294279422916140811172026381128682017304025833279669851) (154484303739508404046404463112343876966072539258308080380398112069830497896487087558285322825403774895370992563536021324428101173452081643496129209335252254720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G032082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (154484303739508404046404463112343876966072539258308080380398112069830497896487087558285322825403774895370992563536021324428101173452081643496129209335252254720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14732771276427116779938169776186359116179708410101707494773684699042367734574040180042774469890954484498118645051576740687189214081962742185223504003072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-36343995122642827764992917404175112386130129775296538492768061108745154729397989898464122872956364595182294279422916140811172026381128682017304025833279669851 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 154484303739508404046404463112343876966072539258308080380398112069830497896487087558285322825403774895370992563536021324428101173452081643496129209335252254720) * (14732771276427116779938169776186359116179708410101707494773684699042367734574040180042774469890954484498118645051576740687189214081962742185223504003072000000000000000000000 : Int) = (16957924273774156995021481993652997444154019621765162553169716999181313181844871931762337798215736912523365175486151346404495414748085053910992037075024775654859367037761173 : Int) * 154484303739508404046404463112343876966072539258308080380398112069830497896487087558285322825403774895370992563536021324428101173452081643496129209335252254720 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082P03LogY) * q11EdgeS001G032082P03LogP6) / ((1 : Rat) - (q11EdgeS001G032082P03LogY ^ 2))))) + ((q11EdgeS001G032082P03LogK : Rat) * L2.lo)) = N3.frac (16957924273774156995021481993652997444154019621765162553169716999181313181844871931762337798215736912523365175486151346404495414748085053910992037075024775654859367037761173) (14732771276427116779938169776186359116179708410101707494773684699042367734574040180042774469890954484498118645051576740687189214081962742185223504003072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (323360428971455954568519965577233405329043766853564113249855473841886522236323895717608426680406678428245124953931550984190940496006605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (401257931790930919601050553538555524587201400670930078910124966415144150380485941709832007338711103624340240424768886556956106944031380892197738206065590272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (154484303739508404046404463112343876966072539258308080380398112069830497896487087558285322825403774895370992563536021324428101173452081643496129209335252254720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-76073811829660722254394822475998295843930800740774550100207569362421912996134905641846217091488352730782292189163014287585871390068424 : Int) * 401257931790930919601050553538555524587201400670930078910124966415144150380485941709832007338711103624340240424768886556956106944031380892197738206065590272 + (632747929150569371829801187424988611646555934184726503486940493492166994524978309917970769374889694313191405712196671793559756258975821344308699 : Int) * 323360428971455954568519965577233405329043766853564113249855473841886522236323895717608426680406678428245124953931550984190940496006605) * (154484303739508404046404463112343876966072539258308080380398112069830497896487087558285322825403774895370992563536021324428101173452081643496129209335252254720 : Int) = (-36343995122155611859546978987866165471812888544328690423445821701060210549409021312679889574319527102763629214801758758412780589100087669697892643398161971621 : Int) * 323360428971455954568519965577233405329043766853564113249855473841886522236323895717608426680406678428245124953931550984190940496006605 * 401257931790930919601050553538555524587201400670930078910124966415144150380485941709832007338711103624340240424768886556956106944031380892197738206065590272 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082P03LogY) * q11EdgeS001G032082P03LogP6) / ((1 : Rat) - (q11EdgeS001G032082P03LogY ^ 2))))) = N3.frac (-36343995122155611859546978987866165471812888544328690423445821701060210549409021312679889574319527102763629214801758758412780589100087669697892643398161971621) (154484303739508404046404463112343876966072539258308080380398112069830497896487087558285322825403774895370992563536021324428101173452081643496129209335252254720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (154484303739508404046404463112343876966072539258308080380398112069830497896487087558285322825403774895370992563536021324428101173452081643496129209335252254720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (869015767978 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (154484303739508404046404463112343876966072539258308080380398112069830497896487087558285322825403774895370992563536021324428101173452081643496129209335252254720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-36343995122155611859546978987866165471812888544328690423445821701060210549409021312679889574319527102763629214801758758412780589100087669697892643398161971621 : Int) * 869015767978 + (1 : Int) * 154484303739508404046404463112343876966072539258308080380398112069830497896487087558285322825403774895370992563536021324428101173452081643496129209335252254720) * (154484303739508404046404463112343876966072539258308080380398112069830497896487087558285322825403774895370992563536021324428101173452081643496129209335252254720 : Int) = (-36343995121977842583738603404842004826273398849858680170954467245066947248688703093422521521152110444341055067239608167136163690783331611784314353852563241381 : Int) * 154484303739508404046404463112343876966072539258308080380398112069830497896487087558285322825403774895370992563536021324428101173452081643496129209335252254720 * 869015767978 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082P03LogY) * q11EdgeS001G032082P03LogP6) / ((1 : Rat) - (q11EdgeS001G032082P03LogY ^ 2))))) + ((q11EdgeS001G032082P03LogUp - q11EdgeS001G032082P03LogDown) / q11EdgeS001G032082P03LogDown)) = N3.frac (-36343995121977842583738603404842004826273398849858680170954467245066947248688703093422521521152110444341055067239608167136163690783331611784314353852563241381) (154484303739508404046404463112343876966072539258308080380398112069830497896487087558285322825403774895370992563536021324428101173452081643496129209335252254720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G032082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (154484303739508404046404463112343876966072539258308080380398112069830497896487087558285322825403774895370992563536021324428101173452081643496129209335252254720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (14732771276427116779938169776186359116179708410101707494773684699042367734574040180042774469890954484498118645051576740687189214081962742185223504003072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-36343995121977842583738603404842004826273398849858680170954467245066947248688703093422521521152110444341055067239608167136163690783331611784314353852563241381 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 154484303739508404046404463112343876966072539258308080380398112069830497896487087558285322825403774895370992563536021324428101173452081643496129209335252254720) * (14732771276427116779938169776186359116179708410101707494773684699042367734574040180042774469890954484498118645051576740687189214081962742185223504003072000000000000000000000 : Int) = (16957924273837574923866246951730630764766883148268014618804038111069705023873497708928824762212359792119866512330988108209624496543288178232151960087531317074555436604361067 : Int) * 154484303739508404046404463112343876966072539258308080380398112069830497896487087558285322825403774895370992563536021324428101173452081643496129209335252254720 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082P03LogY) * q11EdgeS001G032082P03LogP6) / ((1 : Rat) - (q11EdgeS001G032082P03LogY ^ 2))))) + ((q11EdgeS001G032082P03LogUp - q11EdgeS001G032082P03LogDown) / q11EdgeS001G032082P03LogDown)) + ((q11EdgeS001G032082P03LogK : Rat) * L2.hi)) = N3.frac (16957924273837574923866246951730630764766883148268014618804038111069705023873497708928824762212359792119866512330988108209624496543288178232151960087531317074555436604361067) (14732771276427116779938169776186359116179708410101707494773684699042367734574040180042774469890954484498118645051576740687189214081962742185223504003072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14732771276427116779938169776186359116179708410101707494773684699042367734574040180042774469890954484498118645051576740687189214081962742185223504003072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1265575537155 : Int) * 14732771276427116779938169776186359116179708410101707494773684699042367734574040180042774469890954484498118645051576740687189214081962742185223504003072000000000000000000000 ≤ (16957924273774156995021481993652997444154019621765162553169716999181313181844871931762337798215736912523365175486151346404495414748085053910992037075024775654859367037761173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13562716620083252744643354480488246954718226363980318009954656144919662434074418278591625113571138933980142755807164954692946966810555120915493745663479016049826583961141248 rfl
  have hInt115 : (16957924273774156995021481993652997444154019621765162553169716999181313181844871931762337798215736912523365175486151346404495414748085053910992037075024775654859367037761173 : Int) * 1099511627776 < ((1265575537155 : Int)+1) * 14732771276427116779938169776186359116179708410101707494773684699042367734574040180042774469890954484498118645051576740687189214081962742185223504003072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1170054656343864035294815295698112161461482046121389484819028554122705300499621901451149356319815550517975889244411785994242247271407621269729758339592983950173416038858751 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082P03LogY) * q11EdgeS001G032082P03LogP6) / ((1 : Rat) - (q11EdgeS001G032082P03LogY ^ 2))))) + ((q11EdgeS001G032082P03LogK : Rat) * L2.lo))) = N3.frac (1265575537155) 1099511627776 := root129_rdn_cert (1265575537155 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14732771276427116779938169776186359116179708410101707494773684699042367734574040180042774469890954484498118645051576740687189214081962742185223504003072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1265575537161 : Int)-1) * 14732771276427116779938169776186359116179708410101707494773684699042367734574040180042774469890954484498118645051576740687189214081962742185223504003072000000000000000000000 < (16957924273837574923866246951730630764766883148268014618804038111069705023873497708928824762212359792119866512330988108209624496543288178232151960087531317074555436604361067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9627610412237731117015517724262121323510275705588176241174172117521202001881352117788881676070009460316101443911542081697036387320183361885285187866110452411410877610196991 rfl
  have hInt119 : (16957924273837574923866246951730630764766883148268014618804038111069705023873497708928824762212359792119866512330988108209624496543288178232151960087531317074555436604361067 : Int) * 1099511627776 ≤ (1265575537161 : Int) * 14732771276427116779938169776186359116179708410101707494773684699042367734574040180042774469890954484498118645051576740687189214081962742185223504003072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5105160864189385662922652051924237792669432704513531253599512581521165732692688062253892793820945024182017201140034658990152826761779380299938316136961547588589122389803008 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082P03LogY) * q11EdgeS001G032082P03LogP6) / ((1 : Rat) - (q11EdgeS001G032082P03LogY ^ 2))))) + ((q11EdgeS001G032082P03LogUp - q11EdgeS001G032082P03LogDown) / q11EdgeS001G032082P03LogDown)) + ((q11EdgeS001G032082P03LogK : Rat) * L2.hi))) = N3.frac (1265575537161) 1099511627776 := root129_rup_cert (1265575537161 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G032082P03LogPositive.lo = N3.frac (1265575537155) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G032082P03LogPositive.hi = N3.frac (1265575537161) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1265575537155 : Int) * 1099511627776 = (1265575537155 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082P03LogY) * q11EdgeS001G032082P03LogP6) / ((1 : Rat) - (q11EdgeS001G032082P03LogY ^ 2))))) + ((q11EdgeS001G032082P03LogK : Rat) * L2.lo))) = q11EdgeS001G032082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1265575537161 : Int) * 1099511627776 = (1265575537161 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G032082P03LogY * q11EdgeS001G032082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082P03LogY) * q11EdgeS001G032082P03LogP6) / ((1 : Rat) - (q11EdgeS001G032082P03LogY ^ 2))))) + ((q11EdgeS001G032082P03LogUp - q11EdgeS001G032082P03LogDown) / q11EdgeS001G032082P03LogDown)) + ((q11EdgeS001G032082P03LogK : Rat) * L2.hi))) = q11EdgeS001G032082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G032082P03LogValue : QI := ⟨((1265575537155 : Rat) / 1099511627776), ((1265575537161 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G032082P03LogValue_exact : logI q11EdgeS001G032082P03LogArgument = q11EdgeS001G032082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G032082P03LogArgument q11EdgeS001G032082P03LogK q11EdgeS001G032082P03LogPositive q11EdgeS001G032082P03LogValue q11EdgeS001G032082P03LogK_exact q11EdgeS001G032082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P03LogArgument = N3.frac (4970442007736825164676745199592899180999201) (1572197819669233135217364674878834126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1572197819669233135217364674878834126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1572197819669233135217364674878834126562499 rfl
  have hInt7 : (0 : Int) * 1572197819669233135217364674878834126562500 < (4970442007736825164676745199592899180999201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4970442007736825164676745199592899180999200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G032082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082P03LogPositive.lo = N3.frac (1265575537155) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G032082P03LogPositive.hi = N3.frac (1265575537161) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G032082P03LogValue.lo = N3.frac (1265575537155) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G032082P03LogValue.hi = N3.frac (1265575537161) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1265575537155 : Int) * 1099511627776 = (1265575537155 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G032082P03LogPositive.lo = q11EdgeS001G032082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1265575537161 : Int) * 1099511627776 = (1265575537161 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G032082P03LogPositive.hi = q11EdgeS001G032082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G032082P03AtanMagnitude : Rat := ((2223747551623020138351 : Rat) / 159338741012500000000)
def q11EdgeS001G032082P03AtanReduced : Rat := ((159338741012500000000 : Rat) / 2223747551623020138351)
def q11EdgeS001G032082P03AtanRatio : Rat := ((159338741012500000000 : Rat) / 2223747551623020138351)
def q11EdgeS001G032082P03AtanDown : Rat := ((19695895603 : Rat) / 274877906944)
def q11EdgeS001G032082P03AtanUp : Rat := ((78783582413 : Rat) / 1099511627776)
def q11EdgeS001G032082P03AtanIndex : Nat := 0
theorem q11EdgeS001G032082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G032082P03AtanArgument = q11EdgeS001G032082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G032082P03AtanArgument = N3.frac (2223747551623020138351) (159338741012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (159338741012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159338741012499999999 rfl
  have hInt5 : (0 : Int) * 159338741012500000000 ≤ (2223747551623020138351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2223747551623020138351 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G032082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G032082P03AtanMagnitude = N3.frac (2223747551623020138351) (159338741012500000000) := rfl
  have hInt8 : (159338741012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (159338741012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2223747551623020138351 : Int) * 159338741012500000000 = (2223747551623020138351 : Int) * 159338741012500000000 := rfl
  have hBridge11 : q11EdgeS001G032082P03AtanArgument = q11EdgeS001G032082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G032082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G032082P03AtanMagnitude = q11EdgeS001G032082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G032082P03AtanMagnitude = N3.frac (2223747551623020138351) (159338741012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (159338741012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159338741012499999999 rfl
  have hInt5 : (1 : Int) * 159338741012500000000 < (2223747551623020138351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2064408810610520138350 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G032082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (159338741012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2223747551623020138351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2223747551623020138351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 159338741012500000000 * (2223747551623020138351 : Int) = (159338741012500000000 : Int) * 1 * (2223747551623020138351 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G032082P03AtanMagnitude) = N3.frac (159338741012500000000) (2223747551623020138351) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G032082P03AtanReduced = N3.frac (159338741012500000000) (2223747551623020138351) := rfl
  have hInt14 : (2223747551623020138351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2223747551623020138351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (159338741012500000000 : Int) * 2223747551623020138351 = (159338741012500000000 : Int) * 2223747551623020138351 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G032082P03AtanMagnitude) = q11EdgeS001G032082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G032082P03AtanIndex_exact : atIdx q11EdgeS001G032082P03AtanReduced = q11EdgeS001G032082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G032082P03AtanReduced = N3.frac (159338741012500000000) (2223747551623020138351) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2223747551623020138351 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2223747551623020138350 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (159338741012500000000 : Int) * 8 < (1 : Int) * 2223747551623020138351 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 949037623523020138350 rfl
  have hBridge13 : q11EdgeS001G032082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G032082P03AtanIndex]
theorem q11EdgeS001G032082P03AtanRatio_exact : (q11EdgeS001G032082P03AtanReduced - (q11EdgeS001G032082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G032082P03AtanReduced * ((q11EdgeS001G032082P03AtanIndex : Rat) / 4)) = q11EdgeS001G032082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G032082P03AtanReduced = N3.frac (159338741012500000000) (2223747551623020138351) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G032082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G032082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G032082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G032082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2223747551623020138351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2223747551623020138351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((159338741012500000000 : Int) * 1 - (0 : Int) * 2223747551623020138351) * (2223747551623020138351 : Int) = (159338741012500000000 : Int) * 2223747551623020138351 * 1 := rfl
  have hBridge16 : (q11EdgeS001G032082P03AtanReduced - ((q11EdgeS001G032082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (159338741012500000000) (2223747551623020138351) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2223747551623020138351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (159338741012500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2223747551623020138351 * 1 := rfl
  have hBridge22 : (q11EdgeS001G032082P03AtanReduced * ((q11EdgeS001G032082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G032082P03AtanReduced * ((q11EdgeS001G032082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2223747551623020138351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2223747551623020138351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (159338741012500000000 : Int) * 1 * (2223747551623020138351 : Int) = (159338741012500000000 : Int) * 2223747551623020138351 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082P03AtanReduced - ((q11EdgeS001G032082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082P03AtanReduced * ((q11EdgeS001G032082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (159338741012500000000) (2223747551623020138351) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G032082P03AtanRatio = N3.frac (159338741012500000000) (2223747551623020138351) := rfl
  have hInt35 : (2223747551623020138351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2223747551623020138351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (159338741012500000000 : Int) * 2223747551623020138351 = (159338741012500000000 : Int) * 2223747551623020138351 := rfl
  have hBridge38 : ((q11EdgeS001G032082P03AtanReduced - ((q11EdgeS001G032082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082P03AtanReduced * ((q11EdgeS001G032082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G032082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G032082P03AtanDown_exact : rdn q11EdgeS001G032082P03AtanRatio = q11EdgeS001G032082P03AtanDown := by
  have hBridge1 : q11EdgeS001G032082P03AtanRatio = N3.frac (159338741012500000000) (2223747551623020138351) := rfl
  have hInt2 : 0 < (2223747551623020138351 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (78783582412 : Int) * 2223747551623020138351 ≤ (159338741012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1656933937088349717388 rfl
  have hInt4 : (159338741012500000000 : Int) * 1099511627776 < ((78783582412 : Int)+1) * 2223747551623020138351 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566813614534670420962 rfl
  have hBridge5 : (rdn q11EdgeS001G032082P03AtanRatio) = N3.frac (78783582412) 1099511627776 := root129_rdn_cert (78783582412 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082P03AtanDown = N3.frac (19695895603) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (78783582412 : Int) * 274877906944 = (19695895603 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G032082P03AtanRatio) = q11EdgeS001G032082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G032082P03AtanUp_exact : rup q11EdgeS001G032082P03AtanRatio = q11EdgeS001G032082P03AtanUp := by
  have hBridge1 : q11EdgeS001G032082P03AtanRatio = N3.frac (159338741012500000000) (2223747551623020138351) := rfl
  have hInt2 : 0 < (2223747551623020138351 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((78783582413 : Int)-1) * 2223747551623020138351 < (159338741012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1656933937088349717387 rfl
  have hInt4 : (159338741012500000000 : Int) * 1099511627776 ≤ (78783582413 : Int) * 2223747551623020138351 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 566813614534670420963 rfl
  have hBridge5 : (rup q11EdgeS001G032082P03AtanRatio) = N3.frac (78783582413) 1099511627776 := root129_rup_cert (78783582413 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082P03AtanUp = N3.frac (78783582413) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (78783582413 : Int) * 1099511627776 = (78783582413 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G032082P03AtanRatio) = q11EdgeS001G032082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G032082P03AtanH0 : Rat := ((8518438450490308840187460994277605212629126123853881053271937611751449975873738693043071689702492284785860497528756013 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G032082P03AtanH1 : Rat := ((37528884283786861688435078698634981775862608049390749224052116927908528638554981616663291407003 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G032082P03AtanH2 : Rat := ((297839981772260659625692218103768658564850145214886756929998776231237853 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G032082P03AtanH3 : Rat := ((562942617468555480230491157204077885879283530159 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G032082P03AtanH4 : Rat := ((827645146252619085008015 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G032082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082P03AtanP1 : Rat := ((387928303604274733609 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G032082P03AtanP2 : Rat := ((150488368737290353274580824732227914164881 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G032082P03AtanP3 : Rat := ((58378697596431618494057724304196432847418490116000183978185529 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G032082P03AtanP4 : Rat := ((22646749125210668556467313427850227076539577141204089976532311966140337403653744161 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G032082P03AtanP5 : Rat := ((8785314970294567465352355100999129923696753880951005831802096853761744423767158384475133739163714207049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G032082P03AtanP6 : Rat := ((3408072333055610830299059914769658791753222744028624166383796812914250217346201760448701018153446533035310700750543145009841 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G032082P03AtanH6_exact : hsum (-q11EdgeS001G032082P03AtanDown ^ 2) 6 0 = q11EdgeS001G032082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G032082P03AtanDown = N3.frac (19695895603) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19695895603 : Int) * (19695895603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (387928303604274733609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanDown) = N3.frac (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P03AtanDown ^ 2) = (q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanDown) := pow_two q11EdgeS001G032082P03AtanDown
  have hBridge8 : (q11EdgeS001G032082P03AtanDown ^ 2) = N3.frac (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P03AtanDown ^ 2)) = N3.frac (-387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G032082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G032082P03AtanH5_exact : hsum (-q11EdgeS001G032082P03AtanDown ^ 2) 5 1 = q11EdgeS001G032082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G032082P03AtanDown = N3.frac (19695895603) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19695895603 : Int) * (19695895603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (387928303604274733609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanDown) = N3.frac (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P03AtanDown ^ 2) = (q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanDown) := pow_two q11EdgeS001G032082P03AtanDown
  have hBridge8 : (q11EdgeS001G032082P03AtanDown ^ 2) = N3.frac (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P03AtanDown ^ 2)) = N3.frac (-387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-387928303604274733609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P03AtanDown ^ 2)) * q11EdgeS001G032082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082P03AtanDown ^ 2)) * q11EdgeS001G032082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082P03AtanDown ^ 2)) * q11EdgeS001G032082P03AtanH6)) = q11EdgeS001G032082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P03AtanDown ^ 2) 5 0 q11EdgeS001G032082P03AtanH6 q11EdgeS001G032082P03AtanH5 q11EdgeS001G032082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8a60960d77e88147 : q11EdgeS001G032082P03AtanH4 = N3.frac (827645146252619085008015) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G032082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P03AtanH4_exact : hsum (-q11EdgeS001G032082P03AtanDown ^ 2) 4 2 = q11EdgeS001G032082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G032082P03AtanDown = N3.frac (19695895603) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19695895603 : Int) * (19695895603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (387928303604274733609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanDown) = N3.frac (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P03AtanDown ^ 2) = (q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanDown) := pow_two q11EdgeS001G032082P03AtanDown
  have hBridge8 : (q11EdgeS001G032082P03AtanDown ^ 2) = N3.frac (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P03AtanDown ^ 2)) = N3.frac (-387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P03AtanH4 = N3.frac (827645146252619085008015) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8a60960d77e88147
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-387928303604274733609 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-387928303604274733609 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P03AtanDown ^ 2)) * q11EdgeS001G032082P03AtanH5) = N3.frac (-387928303604274733609) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-387928303604274733609 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827645146252619085008015 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082P03AtanDown ^ 2)) * q11EdgeS001G032082P03AtanH5)) = N3.frac (827645146252619085008015) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827645146252619085008015 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827645146252619085008015 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082P03AtanDown ^ 2)) * q11EdgeS001G032082P03AtanH5)) = q11EdgeS001G032082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P03AtanDown ^ 2) 4 1 q11EdgeS001G032082P03AtanH5 q11EdgeS001G032082P03AtanH4 q11EdgeS001G032082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dc16a5f52d4711fb : q11EdgeS001G032082P03AtanH3 = N3.frac (562942617468555480230491157204077885879283530159) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G032082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P03AtanH3_exact : hsum (-q11EdgeS001G032082P03AtanDown ^ 2) 3 3 = q11EdgeS001G032082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G032082P03AtanDown = N3.frac (19695895603) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19695895603 : Int) * (19695895603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (387928303604274733609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanDown) = N3.frac (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P03AtanDown ^ 2) = (q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanDown) := pow_two q11EdgeS001G032082P03AtanDown
  have hBridge8 : (q11EdgeS001G032082P03AtanDown ^ 2) = N3.frac (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P03AtanDown ^ 2)) = N3.frac (-387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P03AtanH3 = N3.frac (562942617468555480230491157204077885879283530159) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_dc16a5f52d4711fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P03AtanH4 = N3.frac (827645146252619085008015) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8a60960d77e88147
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-387928303604274733609 : Int) * (827645146252619085008015 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-321066977572090381227155242560312589754876135 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P03AtanDown ^ 2)) * q11EdgeS001G032082P03AtanH4) = N3.frac (-321066977572090381227155242560312589754876135) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-321066977572090381227155242560312589754876135 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562942617468555480230491157204077885879283530159 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082P03AtanDown ^ 2)) * q11EdgeS001G032082P03AtanH4)) = N3.frac (562942617468555480230491157204077885879283530159) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562942617468555480230491157204077885879283530159 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562942617468555480230491157204077885879283530159 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082P03AtanDown ^ 2)) * q11EdgeS001G032082P03AtanH4)) = q11EdgeS001G032082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P03AtanDown ^ 2) 3 2 q11EdgeS001G032082P03AtanH4 q11EdgeS001G032082P03AtanH3 q11EdgeS001G032082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_96c71a0e2a7f2564 : q11EdgeS001G032082P03AtanH2 = N3.frac (297839981772260659625692218103768658564850145214886756929998776231237853) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G032082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P03AtanH2_exact : hsum (-q11EdgeS001G032082P03AtanDown ^ 2) 2 4 = q11EdgeS001G032082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G032082P03AtanDown = N3.frac (19695895603) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19695895603 : Int) * (19695895603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (387928303604274733609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanDown) = N3.frac (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P03AtanDown ^ 2) = (q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanDown) := pow_two q11EdgeS001G032082P03AtanDown
  have hBridge8 : (q11EdgeS001G032082P03AtanDown ^ 2) = N3.frac (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P03AtanDown ^ 2)) = N3.frac (-387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P03AtanH2 = N3.frac (297839981772260659625692218103768658564850145214886756929998776231237853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_96c71a0e2a7f2564
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P03AtanH3 = N3.frac (562942617468555480230491157204077885879283530159) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_dc16a5f52d4711fb
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-387928303604274733609 : Int) * (562942617468555480230491157204077885879283530159 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-218381374621126883515129036221001268887702428448622148095610842413831 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P03AtanDown ^ 2)) * q11EdgeS001G032082P03AtanH3) = N3.frac (-218381374621126883515129036221001268887702428448622148095610842413831) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-218381374621126883515129036221001268887702428448622148095610842413831 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297839981772260659625692218103768658564850145214886756929998776231237853 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082P03AtanDown ^ 2)) * q11EdgeS001G032082P03AtanH3)) = N3.frac (297839981772260659625692218103768658564850145214886756929998776231237853) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297839981772260659625692218103768658564850145214886756929998776231237853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297839981772260659625692218103768658564850145214886756929998776231237853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082P03AtanDown ^ 2)) * q11EdgeS001G032082P03AtanH3)) = q11EdgeS001G032082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P03AtanDown ^ 2) 2 3 q11EdgeS001G032082P03AtanH3 q11EdgeS001G032082P03AtanH2 q11EdgeS001G032082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7d4cff54149b2b2d : q11EdgeS001G032082P03AtanH1 = N3.frac (37528884283786861688435078698634981775862608049390749224052116927908528638554981616663291407003) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G032082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P03AtanH1_exact : hsum (-q11EdgeS001G032082P03AtanDown ^ 2) 1 5 = q11EdgeS001G032082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G032082P03AtanDown = N3.frac (19695895603) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19695895603 : Int) * (19695895603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (387928303604274733609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanDown) = N3.frac (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P03AtanDown ^ 2) = (q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanDown) := pow_two q11EdgeS001G032082P03AtanDown
  have hBridge8 : (q11EdgeS001G032082P03AtanDown ^ 2) = N3.frac (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P03AtanDown ^ 2)) = N3.frac (-387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P03AtanH1 = N3.frac (37528884283786861688435078698634981775862608049390749224052116927908528638554981616663291407003) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7d4cff54149b2b2d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P03AtanH2 = N3.frac (297839981772260659625692218103768658564850145214886756929998776231237853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_96c71a0e2a7f2564
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-387928303604274733609 : Int) * (297839981772260659625692218103768658564850145214886756929998776231237853 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-115540558874441185805797623170326640368527865555752687703758576160437781071480713605892101477 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P03AtanDown ^ 2)) * q11EdgeS001G032082P03AtanH2) = N3.frac (-115540558874441185805797623170326640368527865555752687703758576160437781071480713605892101477) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-115540558874441185805797623170326640368527865555752687703758576160437781071480713605892101477 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37528884283786861688435078698634981775862608049390749224052116927908528638554981616663291407003 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082P03AtanDown ^ 2)) * q11EdgeS001G032082P03AtanH2)) = N3.frac (37528884283786861688435078698634981775862608049390749224052116927908528638554981616663291407003) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37528884283786861688435078698634981775862608049390749224052116927908528638554981616663291407003 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37528884283786861688435078698634981775862608049390749224052116927908528638554981616663291407003 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082P03AtanDown ^ 2)) * q11EdgeS001G032082P03AtanH2)) = q11EdgeS001G032082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P03AtanDown ^ 2) 1 4 q11EdgeS001G032082P03AtanH2 q11EdgeS001G032082P03AtanH1 q11EdgeS001G032082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e1e3bf46e2156707 : q11EdgeS001G032082P03AtanH0 = N3.frac (8518438450490308840187460994277605212629126123853881053271937611751449975873738693043071689702492284785860497528756013) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G032082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P03AtanH0_exact : hsum (-q11EdgeS001G032082P03AtanDown ^ 2) 0 6 = q11EdgeS001G032082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G032082P03AtanDown = N3.frac (19695895603) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19695895603 : Int) * (19695895603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (387928303604274733609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanDown) = N3.frac (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P03AtanDown ^ 2) = (q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanDown) := pow_two q11EdgeS001G032082P03AtanDown
  have hBridge8 : (q11EdgeS001G032082P03AtanDown ^ 2) = N3.frac (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P03AtanDown ^ 2)) = N3.frac (-387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P03AtanH0 = N3.frac (8518438450490308840187460994277605212629126123853881053271937611751449975873738693043071689702492284785860497528756013) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e1e3bf46e2156707
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P03AtanH1 = N3.frac (37528884283786861688435078698634981775862608049390749224052116927908528638554981616663291407003) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7d4cff54149b2b2d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-387928303604274733609 : Int) * (37528884283786861688435078698634981775862608049390749224052116927908528638554981616663291407003 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-14558516416370564221718627409746152033454911906292240755614678605514145266125979991330346121022258676324876622063827 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P03AtanDown ^ 2)) * q11EdgeS001G032082P03AtanH1) = N3.frac (-14558516416370564221718627409746152033454911906292240755614678605514145266125979991330346121022258676324876622063827) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-14558516416370564221718627409746152033454911906292240755614678605514145266125979991330346121022258676324876622063827 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8518438450490308840187460994277605212629126123853881053271937611751449975873738693043071689702492284785860497528756013 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082P03AtanDown ^ 2)) * q11EdgeS001G032082P03AtanH1)) = N3.frac (8518438450490308840187460994277605212629126123853881053271937611751449975873738693043071689702492284785860497528756013) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8518438450490308840187460994277605212629126123853881053271937611751449975873738693043071689702492284785860497528756013 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8518438450490308840187460994277605212629126123853881053271937611751449975873738693043071689702492284785860497528756013 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082P03AtanDown ^ 2)) * q11EdgeS001G032082P03AtanH1)) = q11EdgeS001G032082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P03AtanDown ^ 2) 0 5 q11EdgeS001G032082P03AtanH1 q11EdgeS001G032082P03AtanH0 q11EdgeS001G032082P03AtanH1_exact hBridge33
theorem q11EdgeS001G032082P03AtanP0_exact : (q11EdgeS001G032082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G032082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G032082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e9695d0f2fe62f96 : q11EdgeS001G032082P03AtanP1 = N3.frac (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G032082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P03AtanP1_exact : (q11EdgeS001G032082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G032082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G032082P03AtanP1 = N3.frac (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e9695d0f2fe62f96
  have hBridge2 : q11EdgeS001G032082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082P03AtanDown = N3.frac (19695895603) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19695895603 : Int) * (19695895603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (387928303604274733609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanDown) = N3.frac (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P03AtanDown ^ 2) = (q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanDown) := pow_two q11EdgeS001G032082P03AtanDown
  have hBridge10 : (q11EdgeS001G032082P03AtanDown ^ 2) = N3.frac (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (387928303604274733609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (387928303604274733609 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P03AtanP0 * (q11EdgeS001G032082P03AtanDown ^ 2)) = N3.frac (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (387928303604274733609 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (387928303604274733609 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P03AtanP0 * (q11EdgeS001G032082P03AtanDown ^ 2)) = q11EdgeS001G032082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P03AtanDown ^ 2) 0 q11EdgeS001G032082P03AtanP0 q11EdgeS001G032082P03AtanP1 q11EdgeS001G032082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_76f8c523bb0c49b6 : q11EdgeS001G032082P03AtanP2 = N3.frac (150488368737290353274580824732227914164881) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G032082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P03AtanP2_exact : (q11EdgeS001G032082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G032082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G032082P03AtanP2 = N3.frac (150488368737290353274580824732227914164881) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_76f8c523bb0c49b6
  have hBridge2 : q11EdgeS001G032082P03AtanP1 = N3.frac (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e9695d0f2fe62f96
  have hBridge3 : q11EdgeS001G032082P03AtanDown = N3.frac (19695895603) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19695895603 : Int) * (19695895603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (387928303604274733609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanDown) = N3.frac (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P03AtanDown ^ 2) = (q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanDown) := pow_two q11EdgeS001G032082P03AtanDown
  have hBridge10 : (q11EdgeS001G032082P03AtanDown ^ 2) = N3.frac (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (387928303604274733609 : Int) * (387928303604274733609 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (150488368737290353274580824732227914164881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P03AtanP1 * (q11EdgeS001G032082P03AtanDown ^ 2)) = N3.frac (150488368737290353274580824732227914164881) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (150488368737290353274580824732227914164881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (150488368737290353274580824732227914164881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P03AtanP1 * (q11EdgeS001G032082P03AtanDown ^ 2)) = q11EdgeS001G032082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P03AtanDown ^ 2) 1 q11EdgeS001G032082P03AtanP1 q11EdgeS001G032082P03AtanP2 q11EdgeS001G032082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a4fb679f7b60261d : q11EdgeS001G032082P03AtanP3 = N3.frac (58378697596431618494057724304196432847418490116000183978185529) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G032082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P03AtanP3_exact : (q11EdgeS001G032082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G032082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G032082P03AtanP3 = N3.frac (58378697596431618494057724304196432847418490116000183978185529) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a4fb679f7b60261d
  have hBridge2 : q11EdgeS001G032082P03AtanP2 = N3.frac (150488368737290353274580824732227914164881) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_76f8c523bb0c49b6
  have hBridge3 : q11EdgeS001G032082P03AtanDown = N3.frac (19695895603) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19695895603 : Int) * (19695895603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (387928303604274733609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanDown) = N3.frac (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P03AtanDown ^ 2) = (q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanDown) := pow_two q11EdgeS001G032082P03AtanDown
  have hBridge10 : (q11EdgeS001G032082P03AtanDown ^ 2) = N3.frac (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (150488368737290353274580824732227914164881 : Int) * (387928303604274733609 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (58378697596431618494057724304196432847418490116000183978185529 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P03AtanP2 * (q11EdgeS001G032082P03AtanDown ^ 2)) = N3.frac (58378697596431618494057724304196432847418490116000183978185529) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58378697596431618494057724304196432847418490116000183978185529 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (58378697596431618494057724304196432847418490116000183978185529 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P03AtanP2 * (q11EdgeS001G032082P03AtanDown ^ 2)) = q11EdgeS001G032082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P03AtanDown ^ 2) 2 q11EdgeS001G032082P03AtanP2 q11EdgeS001G032082P03AtanP3 q11EdgeS001G032082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_08b81da51a67327e : q11EdgeS001G032082P03AtanP4 = N3.frac (22646749125210668556467313427850227076539577141204089976532311966140337403653744161) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G032082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P03AtanP4_exact : (q11EdgeS001G032082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G032082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G032082P03AtanP4 = N3.frac (22646749125210668556467313427850227076539577141204089976532311966140337403653744161) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_08b81da51a67327e
  have hBridge2 : q11EdgeS001G032082P03AtanP3 = N3.frac (58378697596431618494057724304196432847418490116000183978185529) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a4fb679f7b60261d
  have hBridge3 : q11EdgeS001G032082P03AtanDown = N3.frac (19695895603) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19695895603 : Int) * (19695895603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (387928303604274733609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanDown) = N3.frac (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P03AtanDown ^ 2) = (q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanDown) := pow_two q11EdgeS001G032082P03AtanDown
  have hBridge10 : (q11EdgeS001G032082P03AtanDown ^ 2) = N3.frac (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58378697596431618494057724304196432847418490116000183978185529 : Int) * (387928303604274733609 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (22646749125210668556467313427850227076539577141204089976532311966140337403653744161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P03AtanP3 * (q11EdgeS001G032082P03AtanDown ^ 2)) = N3.frac (22646749125210668556467313427850227076539577141204089976532311966140337403653744161) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22646749125210668556467313427850227076539577141204089976532311966140337403653744161 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (22646749125210668556467313427850227076539577141204089976532311966140337403653744161 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P03AtanP3 * (q11EdgeS001G032082P03AtanDown ^ 2)) = q11EdgeS001G032082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P03AtanDown ^ 2) 3 q11EdgeS001G032082P03AtanP3 q11EdgeS001G032082P03AtanP4 q11EdgeS001G032082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_42d3ff89fd23ddde : q11EdgeS001G032082P03AtanP5 = N3.frac (8785314970294567465352355100999129923696753880951005831802096853761744423767158384475133739163714207049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G032082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P03AtanP5_exact : (q11EdgeS001G032082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G032082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G032082P03AtanP5 = N3.frac (8785314970294567465352355100999129923696753880951005831802096853761744423767158384475133739163714207049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_42d3ff89fd23ddde
  have hBridge2 : q11EdgeS001G032082P03AtanP4 = N3.frac (22646749125210668556467313427850227076539577141204089976532311966140337403653744161) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_08b81da51a67327e
  have hBridge3 : q11EdgeS001G032082P03AtanDown = N3.frac (19695895603) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19695895603 : Int) * (19695895603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (387928303604274733609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanDown) = N3.frac (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P03AtanDown ^ 2) = (q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanDown) := pow_two q11EdgeS001G032082P03AtanDown
  have hBridge10 : (q11EdgeS001G032082P03AtanDown ^ 2) = N3.frac (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22646749125210668556467313427850227076539577141204089976532311966140337403653744161 : Int) * (387928303604274733609 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (8785314970294567465352355100999129923696753880951005831802096853761744423767158384475133739163714207049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P03AtanP4 * (q11EdgeS001G032082P03AtanDown ^ 2)) = N3.frac (8785314970294567465352355100999129923696753880951005831802096853761744423767158384475133739163714207049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8785314970294567465352355100999129923696753880951005831802096853761744423767158384475133739163714207049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (8785314970294567465352355100999129923696753880951005831802096853761744423767158384475133739163714207049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P03AtanP4 * (q11EdgeS001G032082P03AtanDown ^ 2)) = q11EdgeS001G032082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P03AtanDown ^ 2) 4 q11EdgeS001G032082P03AtanP4 q11EdgeS001G032082P03AtanP5 q11EdgeS001G032082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4aeafef6455a533e : q11EdgeS001G032082P03AtanP6 = N3.frac (3408072333055610830299059914769658791753222744028624166383796812914250217346201760448701018153446533035310700750543145009841) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G032082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P03AtanP6_exact : (q11EdgeS001G032082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G032082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G032082P03AtanP6 = N3.frac (3408072333055610830299059914769658791753222744028624166383796812914250217346201760448701018153446533035310700750543145009841) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_4aeafef6455a533e
  have hBridge2 : q11EdgeS001G032082P03AtanP5 = N3.frac (8785314970294567465352355100999129923696753880951005831802096853761744423767158384475133739163714207049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_42d3ff89fd23ddde
  have hBridge3 : q11EdgeS001G032082P03AtanDown = N3.frac (19695895603) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19695895603 : Int) * (19695895603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (387928303604274733609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanDown) = N3.frac (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P03AtanDown ^ 2) = (q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanDown) := pow_two q11EdgeS001G032082P03AtanDown
  have hBridge10 : (q11EdgeS001G032082P03AtanDown ^ 2) = N3.frac (387928303604274733609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8785314970294567465352355100999129923696753880951005831802096853761744423767158384475133739163714207049 : Int) * (387928303604274733609 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (3408072333055610830299059914769658791753222744028624166383796812914250217346201760448701018153446533035310700750543145009841 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P03AtanP5 * (q11EdgeS001G032082P03AtanDown ^ 2)) = N3.frac (3408072333055610830299059914769658791753222744028624166383796812914250217346201760448701018153446533035310700750543145009841) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3408072333055610830299059914769658791753222744028624166383796812914250217346201760448701018153446533035310700750543145009841 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (3408072333055610830299059914769658791753222744028624166383796812914250217346201760448701018153446533035310700750543145009841 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P03AtanP5 * (q11EdgeS001G032082P03AtanDown ^ 2)) = q11EdgeS001G032082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P03AtanDown ^ 2) 5 q11EdgeS001G032082P03AtanP5 q11EdgeS001G032082P03AtanP6 q11EdgeS001G032082P03AtanP5_exact hBridge19
def q11EdgeS001G032082P03AtanSeries : QI := ⟨((164800583933752870780916589913371869909120733099218457841463552277155924128201292349851336729985409285245918193402162739239655389886440009006520337285157 : Rat) / (45045 * 2 ^ 494)), ((164800583935848724778919482904180069805788021503987948764327868754084674583492095148505379400171624782465368136214866486515931363625168792902514306596827 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G032082P03AtanShifted : QI := ⟨((164800583933752870780916589913371869909120733099218457841463552277155924128201292349851336729985409285245918193402162739239655389886440009006520337285157 : Rat) / (45045 * 2 ^ 494)), ((164800583935848724778919482904180069805788021503987948764327868754084674583492095148505379400171624782465368136214866486515931363625168792902514306596827 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G032082P03AtanPositive : QI := ⟨((65882948760006025705897462181087273389614789117295753019440424342890009989888525735313211439665523030993039816397660818387649222411307737626217843343005333374395727313 : Rat) / (859165191650390625 * 2 ^ 494)), ((65882948760046000948693833924490688278610802254211092083478614427390170593516083989761777419023230715761963725729255167420286733829146179702184013964368829454566572591 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS001G032082P03AtanValue : QI := ⟨((824229829927 : Rat) / 549755813888), ((103028728741 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_6757af184026a19e : q11EdgeS001G032082P03AtanSeries.lo = N3.frac (164800583933752870780916589913371869909120733099218457841463552277155924128201292349851336729985409285245918193402162739239655389886440009006520337285157) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G032082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_75f0efffd6c9136d : q11EdgeS001G032082P03AtanSeries.hi = N3.frac (164800583935848724778919482904180069805788021503987948764327868754084674583492095148505379400171624782465368136214866486515931363625168792902514306596827) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G032082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P03AtanSeries_exact : atser q11EdgeS001G032082P03AtanRatio = q11EdgeS001G032082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G032082P03AtanRatio q11EdgeS001G032082P03AtanDown q11EdgeS001G032082P03AtanUp q11EdgeS001G032082P03AtanH0 q11EdgeS001G032082P03AtanP6 q11EdgeS001G032082P03AtanSeries
    q11EdgeS001G032082P03AtanDown_exact q11EdgeS001G032082P03AtanUp_exact q11EdgeS001G032082P03AtanH0_exact q11EdgeS001G032082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P03AtanDown = N3.frac (19695895603) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G032082P03AtanUp = N3.frac (78783582413) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G032082P03AtanH0 = N3.frac (8518438450490308840187460994277605212629126123853881053271937611751449975873738693043071689702492284785860497528756013) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e1e3bf46e2156707
  have hBridge7 : q11EdgeS001G032082P03AtanP6 = N3.frac (3408072333055610830299059914769658791753222744028624166383796812914250217346201760448701018153446533035310700750543145009841) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_4aeafef6455a533e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (19695895603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19695895603 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G032082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (19695895603 : Int) * (8518438450490308840187460994277605212629126123853881053271937611751449975873738693043071689702492284785860497528756013 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (167778274421438207079560242692926292668791885292546089251623764770585704708686026007478002382825098170055253569848017922506510839 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanH0) = N3.frac (167778274421438207079560242692926292668791885292546089251623764770585704708686026007478002382825098170055253569848017922506510839) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19695895603 : Int) * (3408072333055610830299059914769658791753222744028624166383796812914250217346201760448701018153446533035310700750543145009841 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (67125036879335956906966433350345277354302592505192973224818164057923194471870849582372429690510090749305770274651471529661118743629123 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanP6) = N3.frac (67125036879335956906966433350345277354302592505192973224818164057923194471870849582372429690510090749305770274651471529661118743629123) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (67125036879335956906966433350345277354302592505192973224818164057923194471870849582372429690510090749305770274651471529661118743629123 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (67125036879335956906966433350345277354302592505192973224818164057923194471870849582372429690510090749305770274651471529661118743629123 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanP6) / (13 : Rat)) = N3.frac (67125036879335956906966433350345277354302592505192973224818164057923194471870849582372429690510090749305770274651471529661118743629123) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((167778274421438207079560242692926292668791885292546089251623764770585704708686026007478002382825098170055253569848017922506510839 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (67125036879335956906966433350345277354302592505192973224818164057923194471870849582372429690510090749305770274651471529661118743629123 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (164800583933752870780916589913371869909120733099218457841463552277155924128201292349851336729985409285245918193402162739239655389886440009006520337285157 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanH0) - ((q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanP6) / (13 : Rat))) = N3.frac (164800583933752870780916589913371869909120733099218457841463552277155924128201292349851336729985409285245918193402162739239655389886440009006520337285157) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((167778274421438207079560242692926292668791885292546089251623764770585704708686026007478002382825098170055253569848017922506510839 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (67125036879335956906966433350345277354302592505192973224818164057923194471870849582372429690510090749305770274651471529661118743629123 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (164800583933753335957422163711553235186503850991990523158429613264460372118078213757589026794973015126183673428331055428227658724584140560559413687107547 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanH0) + ((q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanP6) / (13 : Rat))) = N3.frac (164800583933753335957422163711553235186503850991990523158429613264460372118078213757589026794973015126183673428331055428227658724584140560559413687107547) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((78783582413 : Int) * 274877906944 - (19695895603 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G032082P03AtanUp - q11EdgeS001G032082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((164800583933753335957422163711553235186503850991990523158429613264460372118078213757589026794973015126183673428331055428227658724584140560559413687107547 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (164800583935848724778919482904180069805788021503987948764327868754084674583492095148505379400171624782465368136214866486515931363625168792902514306596827 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanH0) + ((q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G032082P03AtanUp - q11EdgeS001G032082P03AtanDown)) = N3.frac (164800583935848724778919482904180069805788021503987948764327868754084674583492095148505379400171624782465368136214866486515931363625168792902514306596827) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G032082P03AtanSeries.lo = N3.frac (164800583933752870780916589913371869909120733099218457841463552277155924128201292349851336729985409285245918193402162739239655389886440009006520337285157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6757af184026a19e
  have hBridge52 : q11EdgeS001G032082P03AtanSeries.hi = N3.frac (164800583935848724778919482904180069805788021503987948764327868754084674583492095148505379400171624782465368136214866486515931363625168792902514306596827) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_75f0efffd6c9136d
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (164800583933752870780916589913371869909120733099218457841463552277155924128201292349851336729985409285245918193402162739239655389886440009006520337285157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (164800583933752870780916589913371869909120733099218457841463552277155924128201292349851336729985409285245918193402162739239655389886440009006520337285157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanH0) - ((q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanP6) / (13 : Rat))) = q11EdgeS001G032082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (164800583935848724778919482904180069805788021503987948764327868754084674583492095148505379400171624782465368136214866486515931363625168792902514306596827 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (164800583935848724778919482904180069805788021503987948764327868754084674583492095148505379400171624782465368136214866486515931363625168792902514306596827 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanH0) + ((q11EdgeS001G032082P03AtanDown * q11EdgeS001G032082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G032082P03AtanUp - q11EdgeS001G032082P03AtanDown)) = q11EdgeS001G032082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3d216221b806a9d7 : q11EdgeS001G032082P03AtanShifted.lo = N3.frac (164800583933752870780916589913371869909120733099218457841463552277155924128201292349851336729985409285245918193402162739239655389886440009006520337285157) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G032082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b153f666a79650df : q11EdgeS001G032082P03AtanShifted.hi = N3.frac (164800583935848724778919482904180069805788021503987948764327868754084674583492095148505379400171624782465368136214866486515931363625168792902514306596827) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G032082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P03AtanShifted_exact : atanS q11EdgeS001G032082P03AtanReduced = q11EdgeS001G032082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G032082P03AtanReduced q11EdgeS001G032082P03AtanRatio q11EdgeS001G032082P03AtanIndex q11EdgeS001G032082P03AtanSeries q11EdgeS001G032082P03AtanShifted
    q11EdgeS001G032082P03AtanIndex_exact q11EdgeS001G032082P03AtanRatio_exact q11EdgeS001G032082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P03AtanSeries.lo = N3.frac (164800583933752870780916589913371869909120733099218457841463552277155924128201292349851336729985409285245918193402162739239655389886440009006520337285157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6757af184026a19e
  have hBridge5 : q11EdgeS001G032082P03AtanSeries.hi = N3.frac (164800583935848724778919482904180069805788021503987948764327868754084674583492095148505379400171624782465368136214866486515931363625168792902514306596827) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_75f0efffd6c9136d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (164800583933752870780916589913371869909120733099218457841463552277155924128201292349851336729985409285245918193402162739239655389886440009006520337285157 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (164800583933752870780916589913371869909120733099218457841463552277155924128201292349851336729985409285245918193402162739239655389886440009006520337285157 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G032082P03AtanSeries.lo) = N3.frac (164800583933752870780916589913371869909120733099218457841463552277155924128201292349851336729985409285245918193402162739239655389886440009006520337285157) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (164800583935848724778919482904180069805788021503987948764327868754084674583492095148505379400171624782465368136214866486515931363625168792902514306596827 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (164800583935848724778919482904180069805788021503987948764327868754084674583492095148505379400171624782465368136214866486515931363625168792902514306596827 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G032082P03AtanSeries.hi) = N3.frac (164800583935848724778919482904180069805788021503987948764327868754084674583492095148505379400171624782465368136214866486515931363625168792902514306596827) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G032082P03AtanShifted.lo = N3.frac (164800583933752870780916589913371869909120733099218457841463552277155924128201292349851336729985409285245918193402162739239655389886440009006520337285157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3d216221b806a9d7
  have hBridge17 : q11EdgeS001G032082P03AtanShifted.hi = N3.frac (164800583935848724778919482904180069805788021503987948764327868754084674583492095148505379400171624782465368136214866486515931363625168792902514306596827) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b153f666a79650df
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (164800583933752870780916589913371869909120733099218457841463552277155924128201292349851336729985409285245918193402162739239655389886440009006520337285157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (164800583933752870780916589913371869909120733099218457841463552277155924128201292349851336729985409285245918193402162739239655389886440009006520337285157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G032082P03AtanSeries.lo) = q11EdgeS001G032082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (164800583935848724778919482904180069805788021503987948764327868754084674583492095148505379400171624782465368136214866486515931363625168792902514306596827 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (164800583935848724778919482904180069805788021503987948764327868754084674583492095148505379400171624782465368136214866486515931363625168792902514306596827 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G032082P03AtanSeries.hi) = q11EdgeS001G032082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G032082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ecbca16a5bd79346 : q11EdgeS001G032082P03AtanPositive.lo = N3.frac (65882948760006025705897462181087273389614789117295753019440424342890009989888525735313211439665523030993039816397660818387649222411307737626217843343005333374395727313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G032082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a4484d82f950f66 : q11EdgeS001G032082P03AtanPositive.hi = N3.frac (65882948760046000948693833924490688278610802254211092083478614427390170593516083989761777419023230715761963725729255167420286733829146179702184013964368829454566572591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G032082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P03AtanPositive_exact : atanP q11EdgeS001G032082P03AtanMagnitude = q11EdgeS001G032082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G032082P03AtanMagnitude q11EdgeS001G032082P03AtanReduced q11EdgeS001G032082P03AtanShifted q11EdgeS001G032082P03AtanPositive
    q11EdgeS001G032082P03AtanReduced_exact q11EdgeS001G032082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P03AtanMagnitude = N3.frac (2223747551623020138351) (159338741012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (159338741012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159338741012499999999 rfl
  have hInt7 : (1 : Int) * 159338741012500000000 < (2223747551623020138351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2064408810610520138350 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G032082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G032082P03AtanShifted.lo = N3.frac (164800583933752870780916589913371869909120733099218457841463552277155924128201292349851336729985409285245918193402162739239655389886440009006520337285157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3d216221b806a9d7
  have hBridge24 : q11EdgeS001G032082P03AtanShifted.hi = N3.frac (164800583935848724778919482904180069805788021503987948764327868754084674583492095148505379400171624782465368136214866486515931363625168792902514306596827) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b153f666a79650df
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (164800583935848724778919482904180069805788021503987948764327868754084674583492095148505379400171624782465368136214866486515931363625168792902514306596827 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65882948760006025705897462181087273389614789117295753019440424342890009989888525735313211439665523030993039816397660818387649222411307737626217843343005333374395727313 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082P03AtanShifted.hi) = N3.frac (65882948760006025705897462181087273389614789117295753019440424342890009989888525735313211439665523030993039816397660818387649222411307737626217843343005333374395727313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (164800583933752870780916589913371869909120733099218457841463552277155924128201292349851336729985409285245918193402162739239655389886440009006520337285157 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65882948760046000948693833924490688278610802254211092083478614427390170593516083989761777419023230715761963725729255167420286733829146179702184013964368829454566572591 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082P03AtanShifted.lo) = N3.frac (65882948760046000948693833924490688278610802254211092083478614427390170593516083989761777419023230715761963725729255167420286733829146179702184013964368829454566572591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G032082P03AtanPositive.lo = N3.frac (65882948760006025705897462181087273389614789117295753019440424342890009989888525735313211439665523030993039816397660818387649222411307737626217843343005333374395727313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ecbca16a5bd79346
  have hBridge46 : q11EdgeS001G032082P03AtanPositive.hi = N3.frac (65882948760046000948693833924490688278610802254211092083478614427390170593516083989761777419023230715761963725729255167420286733829146179702184013964368829454566572591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7a4484d82f950f66
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (65882948760006025705897462181087273389614789117295753019440424342890009989888525735313211439665523030993039816397660818387649222411307737626217843343005333374395727313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65882948760006025705897462181087273389614789117295753019440424342890009989888525735313211439665523030993039816397660818387649222411307737626217843343005333374395727313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082P03AtanShifted.hi) = q11EdgeS001G032082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (65882948760046000948693833924490688278610802254211092083478614427390170593516083989761777419023230715761963725729255167420286733829146179702184013964368829454566572591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65882948760046000948693833924490688278610802254211092083478614427390170593516083989761777419023230715761963725729255167420286733829146179702184013964368829454566572591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082P03AtanShifted.lo) = q11EdgeS001G032082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G032082P03AtanValue_exact : atanI q11EdgeS001G032082P03AtanArgument = q11EdgeS001G032082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G032082P03AtanArgument q11EdgeS001G032082P03AtanMagnitude q11EdgeS001G032082P03AtanPositive q11EdgeS001G032082P03AtanValue
    q11EdgeS001G032082P03AtanMagnitude_exact q11EdgeS001G032082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P03AtanArgument = N3.frac (2223747551623020138351) (159338741012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (159338741012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159338741012499999999 rfl
  have hInt7 : (0 : Int) * 159338741012500000000 ≤ (2223747551623020138351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2223747551623020138351 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G032082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082P03AtanPositive.lo = N3.frac (65882948760006025705897462181087273389614789117295753019440424342890009989888525735313211439665523030993039816397660818387649222411307737626217843343005333374395727313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ecbca16a5bd79346
  have hBridge10 : q11EdgeS001G032082P03AtanPositive.hi = N3.frac (65882948760046000948693833924490688278610802254211092083478614427390170593516083989761777419023230715761963725729255167420286733829146179702184013964368829454566572591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7a4484d82f950f66
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1648459659854 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (65882948760006025705897462181087273389614789117295753019440424342890009989888525735313211439665523030993039816397660818387649222411307737626217843343005333374395727313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26407364803620533790690569945037988171192212601118421687074580238099119122677210967566425994220098066526974441822626266259232914664494269918358219931384978296052645888 rfl
  have hInt13 : (65882948760006025705897462181087273389614789117295753019440424342890009989888525735313211439665523030993039816397660818387649222411307737626217843343005333374395727313 : Int) * 1099511627776 < ((1648459659854 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17536123774186925603866944809972379404572038441488961278691271401377402744552896019408320384684588133752526843291049148842471480483487233713467085668615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS001G032082P03AtanPositive.lo) = N3.frac (1648459659854) 1099511627776 := root129_rdn_cert (1648459659854 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1648459659856 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (65882948760046000948693833924490688278610802254211092083478614427390170593516083989761777419023230715761963725729255167420286733829146179702184013964368829454566572591 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26417120503592588092432750027108375139492371362101722358983301226585904056455077213120471067579221835314212006907311980742859649849965674091259850026226466087675887615 rfl
  have hInt17 : (65882948760046000948693833924490688278610802254211092083478614427390170593516083989761777419023230715761963725729255167420286733829146179702184013964368829454566572591 : Int) * 1099511627776 ≤ (1648459659856 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17526368074214871302124764727901992436271879680505660606782550412890617810775029773854275311325464364965289278206363434358844745298015829540565455573773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS001G032082P03AtanPositive.hi) = N3.frac (1648459659856) 1099511627776 := root129_rup_cert (1648459659856 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G032082P03AtanValue.lo = N3.frac (824229829927) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G032082P03AtanValue.hi = N3.frac (103028728741) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1648459659854 : Int) * 549755813888 = (824229829927 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G032082P03AtanPositive.lo) = q11EdgeS001G032082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1648459659856 : Int) * 68719476736 = (103028728741 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G032082P03AtanPositive.hi) = q11EdgeS001G032082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G032082P03 : EV := ⟨⟨((-618254379501 : Rat) / 1099511627776), ((-309127189747 : Rat) / 549755813888)⟩, ⟨((1265575537155 : Rat) / 2199023255552), ((1265575537161 : Rat) / 2199023255552)⟩, ⟨((824229829927 : Rat) / 549755813888), ((103028728741 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS001G032082P03AtU_exact : edge q11EdgeS001G032082P03U q11EdgeS001G032082Y = q11EdgeS001G032082P03 := by
  refine q11Edge082_exact q11EdgeS001G032082P03U q11EdgeS001G032082Y q11EdgeS001G032082P03LogArgument q11EdgeS001G032082P03AtanArgument q11EdgeS001G032082P03LogValue q11EdgeS001G032082P03AtanValue q11EdgeS001G032082P03
    q11EdgeS001G032082P03LogArgument_exact q11EdgeS001G032082P03AtanArgument_exact q11EdgeS001G032082P03LogValue_exact q11EdgeS001G032082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P03U = N3.frac (2223747551623020138351) (1253873127421284651250) := rfl
  have hBridge5 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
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
  have hInt17 : 0 < (1253873127421284651250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1253873127421284651249 rfl
  have hInt18 : (0 : Int) * 1253873127421284651250 ≤ (2223747551623020138351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2223747551623020138351 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G032082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003098501937027721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003098501937027720 rfl
  have hInt22 : (0 : Int) * 1003098501937027721 ≤ (127470992810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127470992810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G032082P03LogValue.lo = N3.frac (1265575537155) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G032082P03LogValue.hi = N3.frac (1265575537161) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1265575537155 : Int) * (2199023255552 : Int) = (1265575537155 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P03LogValue.lo) = N3.frac (1265575537155) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1265575537161 : Int) * (2199023255552 : Int) = (1265575537161 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P03LogValue.hi) = N3.frac (1265575537161) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G032082P03AtanValue.lo = N3.frac (824229829927) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G032082P03AtanValue.hi = N3.frac (103028728741) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1265575537155 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-933447718397 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P03LogValue.lo) - (1 : Rat)) = N3.frac (-933447718397) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1253873127421284651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2757296166711121096409863946240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2223747551623020138351 : Int) * (-933447718397 : Int) * (2757296166711121096409863946240000 : Int) = (-2075752078353423122406124227943347 : Int) * 1253873127421284651250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2075752078353423122406124227943347) (2757296166711121096409863946240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4308275260486126713140412416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (127470992810000000 : Int) * (824229829927 : Int) * (4308275260486126713140412416 : Int) = (820823396284469842381796875 : Int) * 1003098501937027721 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G032082Y * q11EdgeS001G032082P03AtanValue.lo) = N3.frac (820823396284469842381796875) (4308275260486126713140412416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2757296166711121096409863946240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4308275260486126713140412416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2757296166711121096409863946240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2075752078353423122406124227943347 : Int) * 4308275260486126713140412416 + (820823396284469842381796875 : Int) * 2757296166711121096409863946240000) * (2757296166711121096409863946240000 : Int) = (-1550425104731362423281774227943347 : Int) * 2757296166711121096409863946240000 * 4308275260486126713140412416 := rfl
  have hBridge57 : ((q11EdgeS001G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P03AtanValue.lo)) = N3.frac (-1550425104731362423281774227943347) (2757296166711121096409863946240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1265575537161 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-933447718391 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P03LogValue.hi) - (1 : Rat)) = N3.frac (-933447718391) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1253873127421284651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2757296166711121096409863946240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2223747551623020138351 : Int) * (-933447718391 : Int) * (2757296166711121096409863946240000 : Int) = (-2075752078340080637096386107113241 : Int) * 1253873127421284651250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2075752078340080637096386107113241) (2757296166711121096409863946240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538534407560765839142551552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (127470992810000000 : Int) * (103028728741 : Int) * (538534407560765839142551552 : Int) = (102602924535683213689140625 : Int) * 1003098501937027721 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS001G032082Y * q11EdgeS001G032082P03AtanValue.hi) = N3.frac (102602924535683213689140625) (538534407560765839142551552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2757296166711121096409863946240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538534407560765839142551552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2757296166711121096409863946240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2075752078340080637096386107113241 : Int) * 538534407560765839142551552 + (102602924535683213689140625 : Int) * 2757296166711121096409863946240000) * (2757296166711121096409863946240000 : Int) = (-1550425104717382583007986107113241 : Int) * 2757296166711121096409863946240000 * 538534407560765839142551552 := rfl
  have hBridge77 : ((q11EdgeS001G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P03AtanValue.hi)) = N3.frac (-1550425104717382583007986107113241) (2757296166711121096409863946240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2757296166711121096409863946240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-618254379501 : Int) * 2757296166711121096409863946240000 ≤ (-1550425104731362423281774227943347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2514448156207731579127297346633728 rfl
  have hInt80 : (-1550425104731362423281774227943347 : Int) * 1099511627776 < ((-618254379501 : Int)+1) * 2757296166711121096409863946240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 242848010503389517282566599606271 rfl
  have hBridge81 : (rdn ((q11EdgeS001G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P03AtanValue.lo))) = N3.frac (-618254379501) 1099511627776 := root129_rdn_cert (-618254379501 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2757296166711121096409863946240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-618254379494 : Int)-1) * 2757296166711121096409863946240000 < (-1550425104717382583007986107113241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1341668091422263240310134075817983 rfl
  have hInt84 : (-1550425104717382583007986107113241 : Int) * 1099511627776 ≤ (-618254379494 : Int) * 2757296166711121096409863946240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1415628075288857856099729870422016 rfl
  have hBridge85 : (rup ((q11EdgeS001G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P03AtanValue.hi))) = N3.frac (-618254379494) 1099511627776 := root129_rup_cert (-618254379494 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G032082P03.g.lo = N3.frac (-618254379501) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-618254379501 : Int) * 1099511627776 = (-618254379501 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P03AtanValue.lo))) = q11EdgeS001G032082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G032082P03.g.hi = N3.frac (-309127189747) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-618254379494 : Int) * 549755813888 = (-309127189747 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P03AtanValue.hi))) = q11EdgeS001G032082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G032082P03.l.lo = N3.frac (1265575537155) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1265575537155 : Int) * 2199023255552 = (1265575537155 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P03LogValue.lo) = q11EdgeS001G032082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G032082P03.l.hi = N3.frac (1265575537161) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1265575537161 : Int) * 2199023255552 = (1265575537161 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P03LogValue.hi) = q11EdgeS001G032082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G032082P03.a.lo = N3.frac (824229829927) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (824229829927 : Int) * 549755813888 = (824229829927 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G032082P03AtanValue.lo = q11EdgeS001G032082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G032082P03.a.hi = N3.frac (103028728741) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (103028728741 : Int) * 68719476736 = (103028728741 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS001G032082P03AtanValue.hi = q11EdgeS001G032082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G032082P03_exact : edge (q11EdgeS001G032082X - pinnedEdge 3) q11EdgeS001G032082Y = q11EdgeS001G032082P03 := by
  rw [q11EdgeS001G032082P03U_exact]
  exact q11EdgeS001G032082P03AtU_exact

end Li2Lean.P0.Q11Data
end
