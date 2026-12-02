/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G029.Coordinates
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
def q11EdgeS002G029082P00U : Rat := ((42061793746980829911 : Rat) / 19669665174960445000)
def q11EdgeS002G029082P00LogArgument : Rat := ((1783371505303596065703256725526312267921 : Rat) / 386895728095051713413007314598025000000)
def q11EdgeS002G029082P00AtanArgument : Rat := ((42061793746980829911 : Rat) / 3765237321875000000)
theorem q11EdgeS002G029082P00U_exact : q11EdgeS002G029082X - pinnedEdge 0 = q11EdgeS002G029082P00U := by
  have hBridge1 : q11EdgeS002G029082X = N3.frac (46979210040720941161) (19669665174960445000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46979210040720941161 : Int) * 32 - (8 : Int) * 19669665174960445000) * (19669665174960445000 : Int) = (42061793746980829911 : Int) * 19669665174960445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G029082X - pinnedEdge 0) = N3.frac (42061793746980829911) (19669665174960445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G029082P00U = N3.frac (42061793746980829911) (19669665174960445000) := rfl
  have hInt9 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42061793746980829911 : Int) * 19669665174960445000 = (42061793746980829911 : Int) * 19669665174960445000 := rfl
  have hBridge12 : (q11EdgeS002G029082X - pinnedEdge 0) = q11EdgeS002G029082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G029082P00LogArgument_exact : q11EdgeS002G029082P00U ^ 2 + q11EdgeS002G029082Y ^ 2 = q11EdgeS002G029082P00LogArgument := by
  have hBridge1 : q11EdgeS002G029082P00U = N3.frac (42061793746980829911) (19669665174960445000) := rfl
  have hInt2 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42061793746980829911 : Int) * (42061793746980829911 : Int) * (386895728095051713413007314598025000000 : Int) = (1769194493213555643349741100526312267921 : Int) * 19669665174960445000 * 19669665174960445000 := rfl
  have hBridge6 : (q11EdgeS002G029082P00U * q11EdgeS002G029082P00U) = N3.frac (1769194493213555643349741100526312267921) (386895728095051713413007314598025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P00U ^ 2) = (q11EdgeS002G029082P00U * q11EdgeS002G029082P00U) := pow_two q11EdgeS002G029082P00U
  have hBridge8 : (q11EdgeS002G029082P00U ^ 2) = N3.frac (1769194493213555643349741100526312267921) (386895728095051713413007314598025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082Y = N3.frac (753047464375000) (3933933034992089) := rfl
  have hInt10 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15475829123802068536520292583921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (753047464375000 : Int) * (753047464375000 : Int) * (15475829123802068536520292583921 : Int) = (567080483601616894140625000000 : Int) * 3933933034992089 * 3933933034992089 := rfl
  have hBridge14 : (q11EdgeS002G029082Y * q11EdgeS002G029082Y) = N3.frac (567080483601616894140625000000) (15475829123802068536520292583921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G029082Y ^ 2) = (q11EdgeS002G029082Y * q11EdgeS002G029082Y) := pow_two q11EdgeS002G029082Y
  have hBridge16 : (q11EdgeS002G029082Y ^ 2) = N3.frac (567080483601616894140625000000) (15475829123802068536520292583921) := hBridge15.trans hBridge14
  have hInt17 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15475829123802068536520292583921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1769194493213555643349741100526312267921 : Int) * 15475829123802068536520292583921 + (567080483601616894140625000000 : Int) * 386895728095051713413007314598025000000) * (386895728095051713413007314598025000000 : Int) = (1783371505303596065703256725526312267921 : Int) * 386895728095051713413007314598025000000 * 15475829123802068536520292583921 := rfl
  have hBridge21 : ((q11EdgeS002G029082P00U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = N3.frac (1783371505303596065703256725526312267921) (386895728095051713413007314598025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G029082P00LogArgument = N3.frac (1783371505303596065703256725526312267921) (386895728095051713413007314598025000000) := rfl
  have hInt23 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1783371505303596065703256725526312267921 : Int) * 386895728095051713413007314598025000000 = (1783371505303596065703256725526312267921 : Int) * 386895728095051713413007314598025000000 := rfl
  have hBridge26 : ((q11EdgeS002G029082P00U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = q11EdgeS002G029082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G029082P00AtanArgument_exact : q11EdgeS002G029082P00U / q11EdgeS002G029082Y = q11EdgeS002G029082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G029082P00U = N3.frac (42061793746980829911) (19669665174960445000) := rfl
  have hBridge2 : q11EdgeS002G029082Y = N3.frac (753047464375000) (3933933034992089) := rfl
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (753047464375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42061793746980829911 : Int) * 3933933034992089 * (3765237321875000000 : Int) = (42061793746980829911 : Int) * 19669665174960445000 * (753047464375000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G029082P00U / q11EdgeS002G029082Y) = N3.frac (42061793746980829911) (3765237321875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G029082P00AtanArgument = N3.frac (42061793746980829911) (3765237321875000000) := rfl
  have hInt10 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (42061793746980829911 : Int) * 3765237321875000000 = (42061793746980829911 : Int) * 3765237321875000000 := rfl
  have hBridge13 : (q11EdgeS002G029082P00U / q11EdgeS002G029082Y) = q11EdgeS002G029082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G029082P00LogK : Int := 2
def q11EdgeS002G029082P00LogDown : Rat := ((1267032409727 : Rat) / 1099511627776)
def q11EdgeS002G029082P00LogUp : Rat := ((9898690701 : Rat) / 8589934592)
def q11EdgeS002G029082P00LogY : Rat := ((167520781951 : Rat) / 2366544037503)
theorem q11EdgeS002G029082P00LogK_exact : logRed q11EdgeS002G029082P00LogArgument = q11EdgeS002G029082P00LogK := by
  have hBridge1 : q11EdgeS002G029082P00LogArgument = N3.frac (1783371505303596065703256725526312267921) (386895728095051713413007314598025000000) := rfl
  have hInt2 : (386895728095051713413007314598025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (192465519894662202172298855477606530481 : Int) * 1783371505303596065703256725526312267921 + (-887157699113330835769566609360654593653 : Int) * 386895728095051713413007314598025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G029082P00LogArgument.num = (1783371505303596065703256725526312267921 : Int) ∧ q11EdgeS002G029082P00LogArgument.den = (386895728095051713413007314598025000000 : Nat) := N3.canonical hInt2 (192465519894662202172298855477606530481) (-887157699113330835769566609360654593653) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 1783371505303596065703256725526312267921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1783371505303596065703256725526312267921 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1783371505303596065703256725526312267921 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 386895728095051713413007314598025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (386895728095051713413007314598025000000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 386895728095051713413007314598025000000 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1547582912380206853652029258392100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1783371505303596065703256725526312267921 : Int) * 1 * (1547582912380206853652029258392100000000 : Int) = (1783371505303596065703256725526312267921 : Int) * 386895728095051713413007314598025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G029082P00LogArgument / pow2z (2 : Int)) = N3.frac (1783371505303596065703256725526312267921) (1547582912380206853652029258392100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1547582912380206853652029258392100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1547582912380206853652029258392099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1783371505303596065703256725526312267921 : Int) * 3 ≤ (4 : Int) * 1547582912380206853652029258392100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 840217133610039217498346856989463196237 rfl
  have hBridge42 : (q11EdgeS002G029082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1547582912380206853652029258392100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1547582912380206853652029258392099999999 rfl
  have hInt45 : (2 : Int) * 1547582912380206853652029258392100000000 ≤ (1783371505303596065703256725526312267921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2254948691150374489805711659794736803763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G029082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 128 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G029082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G029082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1783371505303596065703256725526312267921 : Int) - (Nat.log2 386895728095051713413007314598025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G029082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G029082P00LogDown_exact : rdn (q11EdgeS002G029082P00LogArgument / pow2z q11EdgeS002G029082P00LogK) = q11EdgeS002G029082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G029082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G029082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G029082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P00LogArgument = N3.frac (1783371505303596065703256725526312267921) (386895728095051713413007314598025000000) := rfl
  have hInt10 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1547582912380206853652029258392100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1783371505303596065703256725526312267921 : Int) * 1 * (1547582912380206853652029258392100000000 : Int) = (1783371505303596065703256725526312267921 : Int) * 386895728095051713413007314598025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P00LogArgument / pow2z q11EdgeS002G029082P00LogK) = N3.frac (1783371505303596065703256725526312267921) (1547582912380206853652029258392100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1547582912380206853652029258392100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1267032409727 : Int) * 1547582912380206853652029258392100000000 ≤ (1783371505303596065703256725526312267921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 270136266325786863804051600340237373696 rfl
  have hInt18 : (1783371505303596065703256725526312267921 : Int) * 1099511627776 < ((1267032409727 : Int)+1) * 1547582912380206853652029258392100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277446646054419989847977658051862626303 rfl
  have hBridge19 : (rdn (q11EdgeS002G029082P00LogArgument / pow2z q11EdgeS002G029082P00LogK)) = N3.frac (1267032409727) 1099511627776 := root129_rdn_cert (1267032409727 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G029082P00LogDown = N3.frac (1267032409727) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1267032409727 : Int) * 1099511627776 = (1267032409727 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G029082P00LogArgument / pow2z q11EdgeS002G029082P00LogK)) = q11EdgeS002G029082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G029082P00LogUp_exact : rup (q11EdgeS002G029082P00LogArgument / pow2z q11EdgeS002G029082P00LogK) = q11EdgeS002G029082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G029082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G029082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G029082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P00LogArgument = N3.frac (1783371505303596065703256725526312267921) (386895728095051713413007314598025000000) := rfl
  have hInt10 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1547582912380206853652029258392100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1783371505303596065703256725526312267921 : Int) * 1 * (1547582912380206853652029258392100000000 : Int) = (1783371505303596065703256725526312267921 : Int) * 386895728095051713413007314598025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P00LogArgument / pow2z q11EdgeS002G029082P00LogK) = N3.frac (1783371505303596065703256725526312267921) (1547582912380206853652029258392100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1547582912380206853652029258392100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1267032409728 : Int)-1) * 1547582912380206853652029258392100000000 < (1783371505303596065703256725526312267921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270136266325786863804051600340237373695 rfl
  have hInt18 : (1783371505303596065703256725526312267921 : Int) * 1099511627776 ≤ (1267032409728 : Int) * 1547582912380206853652029258392100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1277446646054419989847977658051862626304 rfl
  have hBridge19 : (rup (q11EdgeS002G029082P00LogArgument / pow2z q11EdgeS002G029082P00LogK)) = N3.frac (1267032409728) 1099511627776 := root129_rup_cert (1267032409728 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G029082P00LogUp = N3.frac (9898690701) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1267032409728 : Int) * 8589934592 = (9898690701 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G029082P00LogArgument / pow2z q11EdgeS002G029082P00LogK)) = q11EdgeS002G029082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G029082P00LogY_exact : logCoordinate q11EdgeS002G029082P00LogDown = q11EdgeS002G029082P00LogY := by
  have hBridge1 : q11EdgeS002G029082P00LogDown = N3.frac (1267032409727) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1267032409727 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (167520781951 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G029082P00LogDown - (1 : Rat)) = N3.frac (167520781951) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1267032409727 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2366544037503 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G029082P00LogDown + (1 : Rat)) = N3.frac (2366544037503) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (167520781951 : Int) * 1099511627776 * (2366544037503 : Int) = (167520781951 : Int) * 1099511627776 * (2366544037503 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G029082P00LogDown - (1 : Rat)) / (q11EdgeS002G029082P00LogDown + (1 : Rat))) = N3.frac (167520781951) (2366544037503) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G029082P00LogDown = ((q11EdgeS002G029082P00LogDown - (1 : Rat)) / (q11EdgeS002G029082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G029082P00LogDown = N3.frac (167520781951) (2366544037503) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G029082P00LogY = N3.frac (167520781951) (2366544037503) := rfl
  have hInt23 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (167520781951 : Int) * 2366544037503 = (167520781951 : Int) * 2366544037503 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G029082P00LogDown = q11EdgeS002G029082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G029082P00LogH0 : Rat := ((708292018779592607576788903119888383507154286938349405397100674782759401033213340966649338909306380379171082295087962865194756 : Rat) / 707107394182413598282144453397299567858371977840267151472943193777988684192814241892382315744943982277555816598737401745702955)
def q11EdgeS002G029082P00LogH1 : Rat := ((42212722510419752542946962588925388338291180195582300739580602749949393780316194833807314448069565401 : Rat) / 126257212825495470716410676747861440984020946594261419690356818834218008963382871762512785636405341995)
def q11EdgeS002G029082P00LogH2 : Rat := ((4524959586842939683862268908633282876977192975665667103951470154522799074336 : Rat) / 22543794509310651203046923017670421146020993144164401159463021500824387968555)
def q11EdgeS002G029082P00LogH3 : Rat := ((115458520986677307685042412727641287891843889096125 : Rat) / 805059227119891316184617109921782747184934134452079)
def q11EdgeS002G029082P00LogH4 : Rat := ((2291052089160010287463804 : Rat) / 20535279165283669125075033)
def q11EdgeS002G029082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082P00LogP1 : Rat := ((28063212385474487366401 : Rat) / 5600530681441000670475009)
def q11EdgeS002G029082P00LogP2 : Rat := ((787543889392248667699846290413644156823692801 : Rat) / 31365943913761999331868199087861665474737693550081)
def q11EdgeS002G029082P00LogP3 : Rat := ((22101011430897302560397004390532686535448417503346976615425952979201 : Rat) / 175665931241381697686079919618211073865098647876605723320491076629800425729)
def q11EdgeS002G029082P00LogP4 : Rat := ((620225377719070403584670281821473914383192260140289845657073204233500343624311742419225601 : Rat) / 983822437601263408179823455178141098576786596838400672911871315591309160753632766980619108855106561)
def q11EdgeS002G029082P00LogP5 : Rat := ((17405516501791408706613254629184621504910232293488925283986528223555828707153961058864169958108986216888366432001 : Rat) / 5509927746875950116484242494004931697597703723430653128360596315153158578125825261499082979830732329435499869600551182434049)
def q11EdgeS002G029082P00LogP6 : Rat := ((488454706268653233187810070630741197529175202103740208300765083274302609708699840223775244052004802521379896381132092709720207538598401 : Rat) / 30858519398901842359036673618090505710885063103000924754490751270578499919283532436104785269567911527832483781307518609084302744939165056429645181441)
theorem q11EdgeS002G029082P00LogH6_exact : hsum (q11EdgeS002G029082P00LogY ^ 2) 6 0 = q11EdgeS002G029082P00LogH6 := by
  have hBridge1 : q11EdgeS002G029082P00LogY = N3.frac (167520781951) (2366544037503) := rfl
  have hInt2 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (167520781951 : Int) * (167520781951 : Int) * (5600530681441000670475009 : Int) = (28063212385474487366401 : Int) * 2366544037503 * 2366544037503 := rfl
  have hBridge6 : (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogY) = N3.frac (28063212385474487366401) (5600530681441000670475009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P00LogY ^ 2) = (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogY) := pow_two q11EdgeS002G029082P00LogY
  have hBridge8 : (q11EdgeS002G029082P00LogY ^ 2) = N3.frac (28063212385474487366401) (5600530681441000670475009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G029082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G029082P00LogH5_exact : hsum (q11EdgeS002G029082P00LogY ^ 2) 5 1 = q11EdgeS002G029082P00LogH5 := by
  have hBridge1 : q11EdgeS002G029082P00LogY = N3.frac (167520781951) (2366544037503) := rfl
  have hInt2 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (167520781951 : Int) * (167520781951 : Int) * (5600530681441000670475009 : Int) = (28063212385474487366401 : Int) * 2366544037503 * 2366544037503 := rfl
  have hBridge6 : (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogY) = N3.frac (28063212385474487366401) (5600530681441000670475009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P00LogY ^ 2) = (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogY) := pow_two q11EdgeS002G029082P00LogY
  have hBridge8 : (q11EdgeS002G029082P00LogY ^ 2) = N3.frac (28063212385474487366401) (5600530681441000670475009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28063212385474487366401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5600530681441000670475009 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G029082P00LogY ^ 2) * q11EdgeS002G029082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082P00LogY ^ 2) * q11EdgeS002G029082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082P00LogY ^ 2) * q11EdgeS002G029082P00LogH6)) = q11EdgeS002G029082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P00LogY ^ 2) 5 0 q11EdgeS002G029082P00LogH6 q11EdgeS002G029082P00LogH5 q11EdgeS002G029082P00LogH6_exact hBridge32
theorem q11EdgeS002G029082P00LogH4_exact : hsum (q11EdgeS002G029082P00LogY ^ 2) 4 2 = q11EdgeS002G029082P00LogH4 := by
  have hBridge1 : q11EdgeS002G029082P00LogY = N3.frac (167520781951) (2366544037503) := rfl
  have hInt2 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (167520781951 : Int) * (167520781951 : Int) * (5600530681441000670475009 : Int) = (28063212385474487366401 : Int) * 2366544037503 * 2366544037503 := rfl
  have hBridge6 : (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogY) = N3.frac (28063212385474487366401) (5600530681441000670475009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P00LogY ^ 2) = (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogY) := pow_two q11EdgeS002G029082P00LogY
  have hBridge8 : (q11EdgeS002G029082P00LogY ^ 2) = N3.frac (28063212385474487366401) (5600530681441000670475009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P00LogH4 = N3.frac (2291052089160010287463804) (20535279165283669125075033) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61605837495851007375225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28063212385474487366401 : Int) * (1 : Int) * (61605837495851007375225099 : Int) = (28063212385474487366401 : Int) * 5600530681441000670475009 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G029082P00LogY ^ 2) * q11EdgeS002G029082P00LogH5) = N3.frac (28063212385474487366401) (61605837495851007375225099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61605837495851007375225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20535279165283669125075033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61605837495851007375225099 + (28063212385474487366401 : Int) * 9) * (20535279165283669125075033 : Int) = (2291052089160010287463804 : Int) * 9 * 61605837495851007375225099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082P00LogY ^ 2) * q11EdgeS002G029082P00LogH5)) = N3.frac (2291052089160010287463804) (20535279165283669125075033) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20535279165283669125075033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20535279165283669125075033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2291052089160010287463804 : Int) * 20535279165283669125075033 = (2291052089160010287463804 : Int) * 20535279165283669125075033 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082P00LogY ^ 2) * q11EdgeS002G029082P00LogH5)) = q11EdgeS002G029082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P00LogY ^ 2) 4 1 q11EdgeS002G029082P00LogH5 q11EdgeS002G029082P00LogH4 q11EdgeS002G029082P00LogH5_exact hBridge32
theorem q11EdgeS002G029082P00LogH3_exact : hsum (q11EdgeS002G029082P00LogY ^ 2) 3 3 = q11EdgeS002G029082P00LogH3 := by
  have hBridge1 : q11EdgeS002G029082P00LogY = N3.frac (167520781951) (2366544037503) := rfl
  have hInt2 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (167520781951 : Int) * (167520781951 : Int) * (5600530681441000670475009 : Int) = (28063212385474487366401 : Int) * 2366544037503 * 2366544037503 := rfl
  have hBridge6 : (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogY) = N3.frac (28063212385474487366401) (5600530681441000670475009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P00LogY ^ 2) = (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogY) := pow_two q11EdgeS002G029082P00LogY
  have hBridge8 : (q11EdgeS002G029082P00LogY ^ 2) = N3.frac (28063212385474487366401) (5600530681441000670475009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P00LogH3 = N3.frac (115458520986677307685042412727641287891843889096125) (805059227119891316184617109921782747184934134452079) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P00LogH4 = N3.frac (2291052089160010287463804) (20535279165283669125075033) := rfl
  have hInt19 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20535279165283669125075033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (115008461017127330883516729988826106740704876350297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28063212385474487366401 : Int) * (2291052089160010287463804 : Int) * (115008461017127330883516729988826106740704876350297 : Int) = (64294281364282400217954676973597307305573249404 : Int) * 5600530681441000670475009 * 20535279165283669125075033 := rfl
  have hBridge23 : ((q11EdgeS002G029082P00LogY ^ 2) * q11EdgeS002G029082P00LogH4) = N3.frac (64294281364282400217954676973597307305573249404) (115008461017127330883516729988826106740704876350297) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (115008461017127330883516729988826106740704876350297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (805059227119891316184617109921782747184934134452079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 115008461017127330883516729988826106740704876350297 + (64294281364282400217954676973597307305573249404 : Int) * 7) * (805059227119891316184617109921782747184934134452079 : Int) = (115458520986677307685042412727641287891843889096125 : Int) * 7 * 115008461017127330883516729988826106740704876350297 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082P00LogY ^ 2) * q11EdgeS002G029082P00LogH4)) = N3.frac (115458520986677307685042412727641287891843889096125) (805059227119891316184617109921782747184934134452079) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (805059227119891316184617109921782747184934134452079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (805059227119891316184617109921782747184934134452079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (115458520986677307685042412727641287891843889096125 : Int) * 805059227119891316184617109921782747184934134452079 = (115458520986677307685042412727641287891843889096125 : Int) * 805059227119891316184617109921782747184934134452079 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082P00LogY ^ 2) * q11EdgeS002G029082P00LogH4)) = q11EdgeS002G029082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P00LogY ^ 2) 3 2 q11EdgeS002G029082P00LogH4 q11EdgeS002G029082P00LogH3 q11EdgeS002G029082P00LogH4_exact hBridge32
theorem q11EdgeS002G029082P00LogH2_exact : hsum (q11EdgeS002G029082P00LogY ^ 2) 2 4 = q11EdgeS002G029082P00LogH2 := by
  have hBridge1 : q11EdgeS002G029082P00LogY = N3.frac (167520781951) (2366544037503) := rfl
  have hInt2 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (167520781951 : Int) * (167520781951 : Int) * (5600530681441000670475009 : Int) = (28063212385474487366401 : Int) * 2366544037503 * 2366544037503 := rfl
  have hBridge6 : (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogY) = N3.frac (28063212385474487366401) (5600530681441000670475009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P00LogY ^ 2) = (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogY) := pow_two q11EdgeS002G029082P00LogY
  have hBridge8 : (q11EdgeS002G029082P00LogY ^ 2) = N3.frac (28063212385474487366401) (5600530681441000670475009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P00LogH2 = N3.frac (4524959586842939683862268908633282876977192975665667103951470154522799074336) (22543794509310651203046923017670421146020993144164401159463021500824387968555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P00LogH3 = N3.frac (115458520986677307685042412727641287891843889096125) (805059227119891316184617109921782747184934134452079) := rfl
  have hInt19 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (805059227119891316184617109921782747184934134452079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4508758901862130240609384603534084229204198628832880231892604300164877593711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28063212385474487366401 : Int) * (115458520986677307685042412727641287891843889096125 : Int) * (4508758901862130240609384603534084229204198628832880231892604300164877593711 : Int) = (3240136996161888650576861019839729554598869366557374411773170871584296125 : Int) * 5600530681441000670475009 * 805059227119891316184617109921782747184934134452079 := rfl
  have hBridge23 : ((q11EdgeS002G029082P00LogY ^ 2) * q11EdgeS002G029082P00LogH3) = N3.frac (3240136996161888650576861019839729554598869366557374411773170871584296125) (4508758901862130240609384603534084229204198628832880231892604300164877593711) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4508758901862130240609384603534084229204198628832880231892604300164877593711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22543794509310651203046923017670421146020993144164401159463021500824387968555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4508758901862130240609384603534084229204198628832880231892604300164877593711 + (3240136996161888650576861019839729554598869366557374411773170871584296125 : Int) * 5) * (22543794509310651203046923017670421146020993144164401159463021500824387968555 : Int) = (4524959586842939683862268908633282876977192975665667103951470154522799074336 : Int) * 5 * 4508758901862130240609384603534084229204198628832880231892604300164877593711 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082P00LogY ^ 2) * q11EdgeS002G029082P00LogH3)) = N3.frac (4524959586842939683862268908633282876977192975665667103951470154522799074336) (22543794509310651203046923017670421146020993144164401159463021500824387968555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22543794509310651203046923017670421146020993144164401159463021500824387968555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22543794509310651203046923017670421146020993144164401159463021500824387968555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4524959586842939683862268908633282876977192975665667103951470154522799074336 : Int) * 22543794509310651203046923017670421146020993144164401159463021500824387968555 = (4524959586842939683862268908633282876977192975665667103951470154522799074336 : Int) * 22543794509310651203046923017670421146020993144164401159463021500824387968555 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082P00LogY ^ 2) * q11EdgeS002G029082P00LogH3)) = q11EdgeS002G029082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P00LogY ^ 2) 2 3 q11EdgeS002G029082P00LogH3 q11EdgeS002G029082P00LogH2 q11EdgeS002G029082P00LogH3_exact hBridge32
theorem q11EdgeS002G029082P00LogH1_exact : hsum (q11EdgeS002G029082P00LogY ^ 2) 1 5 = q11EdgeS002G029082P00LogH1 := by
  have hBridge1 : q11EdgeS002G029082P00LogY = N3.frac (167520781951) (2366544037503) := rfl
  have hInt2 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (167520781951 : Int) * (167520781951 : Int) * (5600530681441000670475009 : Int) = (28063212385474487366401 : Int) * 2366544037503 * 2366544037503 := rfl
  have hBridge6 : (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogY) = N3.frac (28063212385474487366401) (5600530681441000670475009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P00LogY ^ 2) = (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogY) := pow_two q11EdgeS002G029082P00LogY
  have hBridge8 : (q11EdgeS002G029082P00LogY ^ 2) = N3.frac (28063212385474487366401) (5600530681441000670475009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P00LogH1 = N3.frac (42212722510419752542946962588925388338291180195582300739580602749949393780316194833807314448069565401) (126257212825495470716410676747861440984020946594261419690356818834218008963382871762512785636405341995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P00LogH2 = N3.frac (4524959586842939683862268908633282876977192975665667103951470154522799074336) (22543794509310651203046923017670421146020993144164401159463021500824387968555) := rfl
  have hInt19 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22543794509310651203046923017670421146020993144164401159463021500824387968555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126257212825495470716410676747861440984020946594261419690356818834218008963382871762512785636405341995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28063212385474487366401 : Int) * (4524959586842939683862268908633282876977192975665667103951470154522799074336 : Int) * (126257212825495470716410676747861440984020946594261419690356818834218008963382871762512785636405341995 : Int) = (126984901921262304143403672971574676950864664161827509461663138543390792521904246303052569267784736 : Int) * 5600530681441000670475009 * 22543794509310651203046923017670421146020993144164401159463021500824387968555 := rfl
  have hBridge23 : ((q11EdgeS002G029082P00LogY ^ 2) * q11EdgeS002G029082P00LogH2) = N3.frac (126984901921262304143403672971574676950864664161827509461663138543390792521904246303052569267784736) (126257212825495470716410676747861440984020946594261419690356818834218008963382871762512785636405341995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126257212825495470716410676747861440984020946594261419690356818834218008963382871762512785636405341995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126257212825495470716410676747861440984020946594261419690356818834218008963382871762512785636405341995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 126257212825495470716410676747861440984020946594261419690356818834218008963382871762512785636405341995 + (126984901921262304143403672971574676950864664161827509461663138543390792521904246303052569267784736 : Int) * 3) * (126257212825495470716410676747861440984020946594261419690356818834218008963382871762512785636405341995 : Int) = (42212722510419752542946962588925388338291180195582300739580602749949393780316194833807314448069565401 : Int) * 3 * 126257212825495470716410676747861440984020946594261419690356818834218008963382871762512785636405341995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082P00LogY ^ 2) * q11EdgeS002G029082P00LogH2)) = N3.frac (42212722510419752542946962588925388338291180195582300739580602749949393780316194833807314448069565401) (126257212825495470716410676747861440984020946594261419690356818834218008963382871762512785636405341995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126257212825495470716410676747861440984020946594261419690356818834218008963382871762512785636405341995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126257212825495470716410676747861440984020946594261419690356818834218008963382871762512785636405341995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42212722510419752542946962588925388338291180195582300739580602749949393780316194833807314448069565401 : Int) * 126257212825495470716410676747861440984020946594261419690356818834218008963382871762512785636405341995 = (42212722510419752542946962588925388338291180195582300739580602749949393780316194833807314448069565401 : Int) * 126257212825495470716410676747861440984020946594261419690356818834218008963382871762512785636405341995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082P00LogY ^ 2) * q11EdgeS002G029082P00LogH2)) = q11EdgeS002G029082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P00LogY ^ 2) 1 4 q11EdgeS002G029082P00LogH2 q11EdgeS002G029082P00LogH1 q11EdgeS002G029082P00LogH2_exact hBridge32
theorem q11EdgeS002G029082P00LogH0_exact : hsum (q11EdgeS002G029082P00LogY ^ 2) 0 6 = q11EdgeS002G029082P00LogH0 := by
  have hBridge1 : q11EdgeS002G029082P00LogY = N3.frac (167520781951) (2366544037503) := rfl
  have hInt2 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (167520781951 : Int) * (167520781951 : Int) * (5600530681441000670475009 : Int) = (28063212385474487366401 : Int) * 2366544037503 * 2366544037503 := rfl
  have hBridge6 : (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogY) = N3.frac (28063212385474487366401) (5600530681441000670475009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P00LogY ^ 2) = (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogY) := pow_two q11EdgeS002G029082P00LogY
  have hBridge8 : (q11EdgeS002G029082P00LogY ^ 2) = N3.frac (28063212385474487366401) (5600530681441000670475009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P00LogH0 = N3.frac (708292018779592607576788903119888383507154286938349405397100674782759401033213340966649338909306380379171082295087962865194756) (707107394182413598282144453397299567858371977840267151472943193777988684192814241892382315744943982277555816598737401745702955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P00LogH1 = N3.frac (42212722510419752542946962588925388338291180195582300739580602749949393780316194833807314448069565401) (126257212825495470716410676747861440984020946594261419690356818834218008963382871762512785636405341995) := rfl
  have hInt19 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126257212825495470716410676747861440984020946594261419690356818834218008963382871762512785636405341995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (707107394182413598282144453397299567858371977840267151472943193777988684192814241892382315744943982277555816598737401745702955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28063212385474487366401 : Int) * (42212722510419752542946962588925388338291180195582300739580602749949393780316194833807314448069565401 : Int) * (707107394182413598282144453397299567858371977840267151472943193777988684192814241892382315744943982277555816598737401745702955 : Int) = (1184624597179009294644449722588815648782309098082253924157481004770716840399099074267023164362398101615265696350561119491801 : Int) * 5600530681441000670475009 * 126257212825495470716410676747861440984020946594261419690356818834218008963382871762512785636405341995 := rfl
  have hBridge23 : ((q11EdgeS002G029082P00LogY ^ 2) * q11EdgeS002G029082P00LogH1) = N3.frac (1184624597179009294644449722588815648782309098082253924157481004770716840399099074267023164362398101615265696350561119491801) (707107394182413598282144453397299567858371977840267151472943193777988684192814241892382315744943982277555816598737401745702955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (707107394182413598282144453397299567858371977840267151472943193777988684192814241892382315744943982277555816598737401745702955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (707107394182413598282144453397299567858371977840267151472943193777988684192814241892382315744943982277555816598737401745702955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 707107394182413598282144453397299567858371977840267151472943193777988684192814241892382315744943982277555816598737401745702955 + (1184624597179009294644449722588815648782309098082253924157481004770716840399099074267023164362398101615265696350561119491801 : Int) * 1) * (707107394182413598282144453397299567858371977840267151472943193777988684192814241892382315744943982277555816598737401745702955 : Int) = (708292018779592607576788903119888383507154286938349405397100674782759401033213340966649338909306380379171082295087962865194756 : Int) * 1 * 707107394182413598282144453397299567858371977840267151472943193777988684192814241892382315744943982277555816598737401745702955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082P00LogY ^ 2) * q11EdgeS002G029082P00LogH1)) = N3.frac (708292018779592607576788903119888383507154286938349405397100674782759401033213340966649338909306380379171082295087962865194756) (707107394182413598282144453397299567858371977840267151472943193777988684192814241892382315744943982277555816598737401745702955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (707107394182413598282144453397299567858371977840267151472943193777988684192814241892382315744943982277555816598737401745702955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (707107394182413598282144453397299567858371977840267151472943193777988684192814241892382315744943982277555816598737401745702955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (708292018779592607576788903119888383507154286938349405397100674782759401033213340966649338909306380379171082295087962865194756 : Int) * 707107394182413598282144453397299567858371977840267151472943193777988684192814241892382315744943982277555816598737401745702955 = (708292018779592607576788903119888383507154286938349405397100674782759401033213340966649338909306380379171082295087962865194756 : Int) * 707107394182413598282144453397299567858371977840267151472943193777988684192814241892382315744943982277555816598737401745702955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082P00LogY ^ 2) * q11EdgeS002G029082P00LogH1)) = q11EdgeS002G029082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P00LogY ^ 2) 0 5 q11EdgeS002G029082P00LogH1 q11EdgeS002G029082P00LogH0 q11EdgeS002G029082P00LogH1_exact hBridge32
theorem q11EdgeS002G029082P00LogP0_exact : (q11EdgeS002G029082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G029082P00LogP0 := by
  have hBridge1 : q11EdgeS002G029082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G029082P00LogP1_exact : (q11EdgeS002G029082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G029082P00LogP1 := by
  have hBridge1 : q11EdgeS002G029082P00LogP1 = N3.frac (28063212385474487366401) (5600530681441000670475009) := rfl
  have hBridge2 : q11EdgeS002G029082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082P00LogY = N3.frac (167520781951) (2366544037503) := rfl
  have hInt4 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (167520781951 : Int) * (167520781951 : Int) * (5600530681441000670475009 : Int) = (28063212385474487366401 : Int) * 2366544037503 * 2366544037503 := rfl
  have hBridge8 : (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogY) = N3.frac (28063212385474487366401) (5600530681441000670475009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P00LogY ^ 2) = (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogY) := pow_two q11EdgeS002G029082P00LogY
  have hBridge10 : (q11EdgeS002G029082P00LogY ^ 2) = N3.frac (28063212385474487366401) (5600530681441000670475009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (28063212385474487366401 : Int) * (5600530681441000670475009 : Int) = (28063212385474487366401 : Int) * 1 * 5600530681441000670475009 := rfl
  have hBridge15 : (q11EdgeS002G029082P00LogP0 * (q11EdgeS002G029082P00LogY ^ 2)) = N3.frac (28063212385474487366401) (5600530681441000670475009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28063212385474487366401 : Int) * 5600530681441000670475009 = (28063212385474487366401 : Int) * 5600530681441000670475009 := rfl
  have hBridge19 : (q11EdgeS002G029082P00LogP0 * (q11EdgeS002G029082P00LogY ^ 2)) = q11EdgeS002G029082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P00LogY ^ 2) 0 q11EdgeS002G029082P00LogP0 q11EdgeS002G029082P00LogP1 q11EdgeS002G029082P00LogP0_exact hBridge19
theorem q11EdgeS002G029082P00LogP2_exact : (q11EdgeS002G029082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G029082P00LogP2 := by
  have hBridge1 : q11EdgeS002G029082P00LogP2 = N3.frac (787543889392248667699846290413644156823692801) (31365943913761999331868199087861665474737693550081) := rfl
  have hBridge2 : q11EdgeS002G029082P00LogP1 = N3.frac (28063212385474487366401) (5600530681441000670475009) := rfl
  have hBridge3 : q11EdgeS002G029082P00LogY = N3.frac (167520781951) (2366544037503) := rfl
  have hInt4 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (167520781951 : Int) * (167520781951 : Int) * (5600530681441000670475009 : Int) = (28063212385474487366401 : Int) * 2366544037503 * 2366544037503 := rfl
  have hBridge8 : (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogY) = N3.frac (28063212385474487366401) (5600530681441000670475009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P00LogY ^ 2) = (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogY) := pow_two q11EdgeS002G029082P00LogY
  have hBridge10 : (q11EdgeS002G029082P00LogY ^ 2) = N3.frac (28063212385474487366401) (5600530681441000670475009) := hBridge9.trans hBridge8
  have hInt11 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31365943913761999331868199087861665474737693550081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28063212385474487366401 : Int) * (28063212385474487366401 : Int) * (31365943913761999331868199087861665474737693550081 : Int) = (787543889392248667699846290413644156823692801 : Int) * 5600530681441000670475009 * 5600530681441000670475009 := rfl
  have hBridge15 : (q11EdgeS002G029082P00LogP1 * (q11EdgeS002G029082P00LogY ^ 2)) = N3.frac (787543889392248667699846290413644156823692801) (31365943913761999331868199087861665474737693550081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31365943913761999331868199087861665474737693550081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31365943913761999331868199087861665474737693550081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (787543889392248667699846290413644156823692801 : Int) * 31365943913761999331868199087861665474737693550081 = (787543889392248667699846290413644156823692801 : Int) * 31365943913761999331868199087861665474737693550081 := rfl
  have hBridge19 : (q11EdgeS002G029082P00LogP1 * (q11EdgeS002G029082P00LogY ^ 2)) = q11EdgeS002G029082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P00LogY ^ 2) 1 q11EdgeS002G029082P00LogP1 q11EdgeS002G029082P00LogP2 q11EdgeS002G029082P00LogP1_exact hBridge19
theorem q11EdgeS002G029082P00LogP3_exact : (q11EdgeS002G029082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G029082P00LogP3 := by
  have hBridge1 : q11EdgeS002G029082P00LogP3 = N3.frac (22101011430897302560397004390532686535448417503346976615425952979201) (175665931241381697686079919618211073865098647876605723320491076629800425729) := rfl
  have hBridge2 : q11EdgeS002G029082P00LogP2 = N3.frac (787543889392248667699846290413644156823692801) (31365943913761999331868199087861665474737693550081) := rfl
  have hBridge3 : q11EdgeS002G029082P00LogY = N3.frac (167520781951) (2366544037503) := rfl
  have hInt4 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (167520781951 : Int) * (167520781951 : Int) * (5600530681441000670475009 : Int) = (28063212385474487366401 : Int) * 2366544037503 * 2366544037503 := rfl
  have hBridge8 : (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogY) = N3.frac (28063212385474487366401) (5600530681441000670475009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P00LogY ^ 2) = (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogY) := pow_two q11EdgeS002G029082P00LogY
  have hBridge10 : (q11EdgeS002G029082P00LogY ^ 2) = N3.frac (28063212385474487366401) (5600530681441000670475009) := hBridge9.trans hBridge8
  have hInt11 : (31365943913761999331868199087861665474737693550081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (175665931241381697686079919618211073865098647876605723320491076629800425729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (787543889392248667699846290413644156823692801 : Int) * (28063212385474487366401 : Int) * (175665931241381697686079919618211073865098647876605723320491076629800425729 : Int) = (22101011430897302560397004390532686535448417503346976615425952979201 : Int) * 31365943913761999331868199087861665474737693550081 * 5600530681441000670475009 := rfl
  have hBridge15 : (q11EdgeS002G029082P00LogP2 * (q11EdgeS002G029082P00LogY ^ 2)) = N3.frac (22101011430897302560397004390532686535448417503346976615425952979201) (175665931241381697686079919618211073865098647876605723320491076629800425729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (175665931241381697686079919618211073865098647876605723320491076629800425729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (175665931241381697686079919618211073865098647876605723320491076629800425729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22101011430897302560397004390532686535448417503346976615425952979201 : Int) * 175665931241381697686079919618211073865098647876605723320491076629800425729 = (22101011430897302560397004390532686535448417503346976615425952979201 : Int) * 175665931241381697686079919618211073865098647876605723320491076629800425729 := rfl
  have hBridge19 : (q11EdgeS002G029082P00LogP2 * (q11EdgeS002G029082P00LogY ^ 2)) = q11EdgeS002G029082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P00LogY ^ 2) 2 q11EdgeS002G029082P00LogP2 q11EdgeS002G029082P00LogP3 q11EdgeS002G029082P00LogP2_exact hBridge19
theorem q11EdgeS002G029082P00LogP4_exact : (q11EdgeS002G029082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G029082P00LogP4 := by
  have hBridge1 : q11EdgeS002G029082P00LogP4 = N3.frac (620225377719070403584670281821473914383192260140289845657073204233500343624311742419225601) (983822437601263408179823455178141098576786596838400672911871315591309160753632766980619108855106561) := rfl
  have hBridge2 : q11EdgeS002G029082P00LogP3 = N3.frac (22101011430897302560397004390532686535448417503346976615425952979201) (175665931241381697686079919618211073865098647876605723320491076629800425729) := rfl
  have hBridge3 : q11EdgeS002G029082P00LogY = N3.frac (167520781951) (2366544037503) := rfl
  have hInt4 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (167520781951 : Int) * (167520781951 : Int) * (5600530681441000670475009 : Int) = (28063212385474487366401 : Int) * 2366544037503 * 2366544037503 := rfl
  have hBridge8 : (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogY) = N3.frac (28063212385474487366401) (5600530681441000670475009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P00LogY ^ 2) = (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogY) := pow_two q11EdgeS002G029082P00LogY
  have hBridge10 : (q11EdgeS002G029082P00LogY ^ 2) = N3.frac (28063212385474487366401) (5600530681441000670475009) := hBridge9.trans hBridge8
  have hInt11 : (175665931241381697686079919618211073865098647876605723320491076629800425729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (983822437601263408179823455178141098576786596838400672911871315591309160753632766980619108855106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22101011430897302560397004390532686535448417503346976615425952979201 : Int) * (28063212385474487366401 : Int) * (983822437601263408179823455178141098576786596838400672911871315591309160753632766980619108855106561 : Int) = (620225377719070403584670281821473914383192260140289845657073204233500343624311742419225601 : Int) * 175665931241381697686079919618211073865098647876605723320491076629800425729 * 5600530681441000670475009 := rfl
  have hBridge15 : (q11EdgeS002G029082P00LogP3 * (q11EdgeS002G029082P00LogY ^ 2)) = N3.frac (620225377719070403584670281821473914383192260140289845657073204233500343624311742419225601) (983822437601263408179823455178141098576786596838400672911871315591309160753632766980619108855106561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (983822437601263408179823455178141098576786596838400672911871315591309160753632766980619108855106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (983822437601263408179823455178141098576786596838400672911871315591309160753632766980619108855106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (620225377719070403584670281821473914383192260140289845657073204233500343624311742419225601 : Int) * 983822437601263408179823455178141098576786596838400672911871315591309160753632766980619108855106561 = (620225377719070403584670281821473914383192260140289845657073204233500343624311742419225601 : Int) * 983822437601263408179823455178141098576786596838400672911871315591309160753632766980619108855106561 := rfl
  have hBridge19 : (q11EdgeS002G029082P00LogP3 * (q11EdgeS002G029082P00LogY ^ 2)) = q11EdgeS002G029082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P00LogY ^ 2) 3 q11EdgeS002G029082P00LogP3 q11EdgeS002G029082P00LogP4 q11EdgeS002G029082P00LogP3_exact hBridge19
theorem q11EdgeS002G029082P00LogP5_exact : (q11EdgeS002G029082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G029082P00LogP5 := by
  have hBridge1 : q11EdgeS002G029082P00LogP5 = N3.frac (17405516501791408706613254629184621504910232293488925283986528223555828707153961058864169958108986216888366432001) (5509927746875950116484242494004931697597703723430653128360596315153158578125825261499082979830732329435499869600551182434049) := rfl
  have hBridge2 : q11EdgeS002G029082P00LogP4 = N3.frac (620225377719070403584670281821473914383192260140289845657073204233500343624311742419225601) (983822437601263408179823455178141098576786596838400672911871315591309160753632766980619108855106561) := rfl
  have hBridge3 : q11EdgeS002G029082P00LogY = N3.frac (167520781951) (2366544037503) := rfl
  have hInt4 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (167520781951 : Int) * (167520781951 : Int) * (5600530681441000670475009 : Int) = (28063212385474487366401 : Int) * 2366544037503 * 2366544037503 := rfl
  have hBridge8 : (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogY) = N3.frac (28063212385474487366401) (5600530681441000670475009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P00LogY ^ 2) = (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogY) := pow_two q11EdgeS002G029082P00LogY
  have hBridge10 : (q11EdgeS002G029082P00LogY ^ 2) = N3.frac (28063212385474487366401) (5600530681441000670475009) := hBridge9.trans hBridge8
  have hInt11 : (983822437601263408179823455178141098576786596838400672911871315591309160753632766980619108855106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5509927746875950116484242494004931697597703723430653128360596315153158578125825261499082979830732329435499869600551182434049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (620225377719070403584670281821473914383192260140289845657073204233500343624311742419225601 : Int) * (28063212385474487366401 : Int) * (5509927746875950116484242494004931697597703723430653128360596315153158578125825261499082979830732329435499869600551182434049 : Int) = (17405516501791408706613254629184621504910232293488925283986528223555828707153961058864169958108986216888366432001 : Int) * 983822437601263408179823455178141098576786596838400672911871315591309160753632766980619108855106561 * 5600530681441000670475009 := rfl
  have hBridge15 : (q11EdgeS002G029082P00LogP4 * (q11EdgeS002G029082P00LogY ^ 2)) = N3.frac (17405516501791408706613254629184621504910232293488925283986528223555828707153961058864169958108986216888366432001) (5509927746875950116484242494004931697597703723430653128360596315153158578125825261499082979830732329435499869600551182434049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5509927746875950116484242494004931697597703723430653128360596315153158578125825261499082979830732329435499869600551182434049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5509927746875950116484242494004931697597703723430653128360596315153158578125825261499082979830732329435499869600551182434049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17405516501791408706613254629184621504910232293488925283986528223555828707153961058864169958108986216888366432001 : Int) * 5509927746875950116484242494004931697597703723430653128360596315153158578125825261499082979830732329435499869600551182434049 = (17405516501791408706613254629184621504910232293488925283986528223555828707153961058864169958108986216888366432001 : Int) * 5509927746875950116484242494004931697597703723430653128360596315153158578125825261499082979830732329435499869600551182434049 := rfl
  have hBridge19 : (q11EdgeS002G029082P00LogP4 * (q11EdgeS002G029082P00LogY ^ 2)) = q11EdgeS002G029082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P00LogY ^ 2) 4 q11EdgeS002G029082P00LogP4 q11EdgeS002G029082P00LogP5 q11EdgeS002G029082P00LogP4_exact hBridge19
theorem q11EdgeS002G029082P00LogP6_exact : (q11EdgeS002G029082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G029082P00LogP6 := by
  have hBridge1 : q11EdgeS002G029082P00LogP6 = N3.frac (488454706268653233187810070630741197529175202103740208300765083274302609708699840223775244052004802521379896381132092709720207538598401) (30858519398901842359036673618090505710885063103000924754490751270578499919283532436104785269567911527832483781307518609084302744939165056429645181441) := rfl
  have hBridge2 : q11EdgeS002G029082P00LogP5 = N3.frac (17405516501791408706613254629184621504910232293488925283986528223555828707153961058864169958108986216888366432001) (5509927746875950116484242494004931697597703723430653128360596315153158578125825261499082979830732329435499869600551182434049) := rfl
  have hBridge3 : q11EdgeS002G029082P00LogY = N3.frac (167520781951) (2366544037503) := rfl
  have hInt4 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (167520781951 : Int) * (167520781951 : Int) * (5600530681441000670475009 : Int) = (28063212385474487366401 : Int) * 2366544037503 * 2366544037503 := rfl
  have hBridge8 : (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogY) = N3.frac (28063212385474487366401) (5600530681441000670475009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P00LogY ^ 2) = (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogY) := pow_two q11EdgeS002G029082P00LogY
  have hBridge10 : (q11EdgeS002G029082P00LogY ^ 2) = N3.frac (28063212385474487366401) (5600530681441000670475009) := hBridge9.trans hBridge8
  have hInt11 : (5509927746875950116484242494004931697597703723430653128360596315153158578125825261499082979830732329435499869600551182434049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30858519398901842359036673618090505710885063103000924754490751270578499919283532436104785269567911527832483781307518609084302744939165056429645181441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17405516501791408706613254629184621504910232293488925283986528223555828707153961058864169958108986216888366432001 : Int) * (28063212385474487366401 : Int) * (30858519398901842359036673618090505710885063103000924754490751270578499919283532436104785269567911527832483781307518609084302744939165056429645181441 : Int) = (488454706268653233187810070630741197529175202103740208300765083274302609708699840223775244052004802521379896381132092709720207538598401 : Int) * 5509927746875950116484242494004931697597703723430653128360596315153158578125825261499082979830732329435499869600551182434049 * 5600530681441000670475009 := rfl
  have hBridge15 : (q11EdgeS002G029082P00LogP5 * (q11EdgeS002G029082P00LogY ^ 2)) = N3.frac (488454706268653233187810070630741197529175202103740208300765083274302609708699840223775244052004802521379896381132092709720207538598401) (30858519398901842359036673618090505710885063103000924754490751270578499919283532436104785269567911527832483781307518609084302744939165056429645181441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30858519398901842359036673618090505710885063103000924754490751270578499919283532436104785269567911527832483781307518609084302744939165056429645181441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30858519398901842359036673618090505710885063103000924754490751270578499919283532436104785269567911527832483781307518609084302744939165056429645181441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (488454706268653233187810070630741197529175202103740208300765083274302609708699840223775244052004802521379896381132092709720207538598401 : Int) * 30858519398901842359036673618090505710885063103000924754490751270578499919283532436104785269567911527832483781307518609084302744939165056429645181441 = (488454706268653233187810070630741197529175202103740208300765083274302609708699840223775244052004802521379896381132092709720207538598401 : Int) * 30858519398901842359036673618090505710885063103000924754490751270578499919283532436104785269567911527832483781307518609084302744939165056429645181441 := rfl
  have hBridge19 : (q11EdgeS002G029082P00LogP5 * (q11EdgeS002G029082P00LogY ^ 2)) = q11EdgeS002G029082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P00LogY ^ 2) 5 q11EdgeS002G029082P00LogP5 q11EdgeS002G029082P00LogP6 q11EdgeS002G029082P00LogP5_exact hBridge19
def q11EdgeS002G029082P00LogPositive : QI := ⟨((420042506179 : Rat) / 274877906944), ((840085012359 : Rat) / 549755813888)⟩
theorem q11EdgeS002G029082P00LogPositive_exact : logPos q11EdgeS002G029082P00LogArgument q11EdgeS002G029082P00LogK = q11EdgeS002G029082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G029082P00LogArgument q11EdgeS002G029082P00LogK q11EdgeS002G029082P00LogDown q11EdgeS002G029082P00LogUp q11EdgeS002G029082P00LogY q11EdgeS002G029082P00LogH0 q11EdgeS002G029082P00LogP6 q11EdgeS002G029082P00LogPositive
    q11EdgeS002G029082P00LogDown_exact q11EdgeS002G029082P00LogUp_exact q11EdgeS002G029082P00LogY_exact q11EdgeS002G029082P00LogH0_exact q11EdgeS002G029082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P00LogDown = N3.frac (1267032409727) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G029082P00LogUp = N3.frac (9898690701) (8589934592) := rfl
  have hBridge6 : q11EdgeS002G029082P00LogY = N3.frac (167520781951) (2366544037503) := rfl
  have hBridge7 : q11EdgeS002G029082P00LogH0 = N3.frac (708292018779592607576788903119888383507154286938349405397100674782759401033213340966649338909306380379171082295087962865194756) (707107394182413598282144453397299567858371977840267151472943193777988684192814241892382315744943982277555816598737401745702955) := rfl
  have hBridge8 : q11EdgeS002G029082P00LogP6 = N3.frac (488454706268653233187810070630741197529175202103740208300765083274302609708699840223775244052004802521379896381132092709720207538598401) (30858519398901842359036673618090505710885063103000924754490751270578499919283532436104785269567911527832483781307518609084302744939165056429645181441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1267032409727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1267032409726 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G029082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2366544037503 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2366544037502 rfl
  have hInt15 : (0 : Int) * 2366544037503 ≤ (167520781951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167520781951 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G029082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (707107394182413598282144453397299567858371977840267151472943193777988684192814241892382315744943982277555816598737401745702955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1673400787576674410556076439695922344276748747318541470658923859265925048900309010548078528722316698977690219792018195579331631606617921365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (167520781951 : Int) * (708292018779592607576788903119888383507154286938349405397100674782759401033213340966649338909306380379171082295087962865194756 : Int) * (1673400787576674410556076439695922344276748747318541470658923859265925048900309010548078528722316698977690219792018195579331631606617921365 : Int) = (118653632835609730342482764328303285504959857950714118121378204707877601914580296200938279466504214312152183579280107265505075927024648956 : Int) * 2366544037503 * 707107394182413598282144453397299567858371977840267151472943193777988684192814241892382315744943982277555816598737401745702955 := rfl
  have hBridge21 : (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogH0) = N3.frac (118653632835609730342482764328303285504959857950714118121378204707877601914580296200938279466504214312152183579280107265505075927024648956) (1673400787576674410556076439695922344276748747318541470658923859265925048900309010548078528722316698977690219792018195579331631606617921365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1673400787576674410556076439695922344276748747318541470658923859265925048900309010548078528722316698977690219792018195579331631606617921365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1673400787576674410556076439695922344276748747318541470658923859265925048900309010548078528722316698977690219792018195579331631606617921365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (118653632835609730342482764328303285504959857950714118121378204707877601914580296200938279466504214312152183579280107265505075927024648956 : Int) * (1673400787576674410556076439695922344276748747318541470658923859265925048900309010548078528722316698977690219792018195579331631606617921365 : Int) = (237307265671219460684965528656606571009919715901428236242756409415755203829160592401876558933008428624304367158560214531010151854049297912 : Int) * 1 * 1673400787576674410556076439695922344276748747318541470658923859265925048900309010548078528722316698977690219792018195579331631606617921365 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogH0)) = N3.frac (237307265671219460684965528656606571009919715901428236242756409415755203829160592401876558933008428624304367158560214531010151854049297912) (1673400787576674410556076439695922344276748747318541470658923859265925048900309010548078528722316698977690219792018195579331631606617921365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (30858519398901842359036673618090505710885063103000924754490751270578499919283532436104785269567911527832483781307518609084302744939165056429645181441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (73028045089641814640739879721802748446309016451350742024035241542546570413486410458359479902222085583328183526052259569592672551707917272756745337549093143581823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (167520781951 : Int) * (488454706268653233187810070630741197529175202103740208300765083274302609708699840223775244052004802521379896381132092709720207538598401 : Int) * (73028045089641814640739879721802748446309016451350742024035241542546570413486410458359479902222085583328183526052259569592672551707917272756745337549093143581823 : Int) = (81826314341770811103286287473334305188797578992497019916303787741668804602601361561835591704867706227588896637298603293353355625292009150078260351 : Int) * 2366544037503 * 30858519398901842359036673618090505710885063103000924754490751270578499919283532436104785269567911527832483781307518609084302744939165056429645181441 := rfl
  have hBridge31 : (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogP6) = N3.frac (81826314341770811103286287473334305188797578992497019916303787741668804602601361561835591704867706227588896637298603293353355625292009150078260351) (73028045089641814640739879721802748446309016451350742024035241542546570413486410458359479902222085583328183526052259569592672551707917272756745337549093143581823) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2366544037503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (167520781951 : Int) * (167520781951 : Int) * (5600530681441000670475009 : Int) = (28063212385474487366401 : Int) * 2366544037503 * 2366544037503 := rfl
  have hBridge36 : (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogY) = N3.frac (28063212385474487366401) (5600530681441000670475009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G029082P00LogY ^ 2) = (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogY) := pow_two q11EdgeS002G029082P00LogY
  have hBridge38 : (q11EdgeS002G029082P00LogY ^ 2) = N3.frac (28063212385474487366401) (5600530681441000670475009) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5600530681441000670475009 - (28063212385474487366401 : Int) * 1) * (5600530681441000670475009 : Int) = (5572467469055526183108608 : Int) * 1 * 5600530681441000670475009 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G029082P00LogY ^ 2)) = N3.frac (5572467469055526183108608) (5600530681441000670475009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (73028045089641814640739879721802748446309016451350742024035241542546570413486410458359479902222085583328183526052259569592672551707917272756745337549093143581823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5600530681441000670475009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (72662115206204532892780966933028172482856773968236372571403457827914053849562570813740947192335310953795762072280617035007448801679037739989248901896032407781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5572467469055526183108608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (81826314341770811103286287473334305188797578992497019916303787741668804602601361561835591704867706227588896637298603293353355625292009150078260351 : Int) * 5600530681441000670475009 * (72662115206204532892780966933028172482856773968236372571403457827914053849562570813740947192335310953795762072280617035007448801679037739989248901896032407781376 : Int) = (81826314341770811103286287473334305188797578992497019916303787741668804602601361561835591704867706227588896637298603293353355625292009150078260351 : Int) * 73028045089641814640739879721802748446309016451350742024035241542546570413486410458359479902222085583328183526052259569592672551707917272756745337549093143581823 * (5572467469055526183108608 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogP6) / ((1 : Rat) - (q11EdgeS002G029082P00LogY ^ 2))) = N3.frac (81826314341770811103286287473334305188797578992497019916303787741668804602601361561835591704867706227588896637298603293353355625292009150078260351) (72662115206204532892780966933028172482856773968236372571403457827914053849562570813740947192335310953795762072280617035007448801679037739989248901896032407781376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (72662115206204532892780966933028172482856773968236372571403457827914053849562570813740947192335310953795762072280617035007448801679037739989248901896032407781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (36331057603102266446390483466514086241428386984118186285701728913957026924781285406870473596167655476897881036140308517503724400839518869994624450948016203890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (81826314341770811103286287473334305188797578992497019916303787741668804602601361561835591704867706227588896637298603293353355625292009150078260351 : Int) * (36331057603102266446390483466514086241428386984118186285701728913957026924781285406870473596167655476897881036140308517503724400839518869994624450948016203890688 : Int) = (81826314341770811103286287473334305188797578992497019916303787741668804602601361561835591704867706227588896637298603293353355625292009150078260351 : Int) * 1 * 72662115206204532892780966933028172482856773968236372571403457827914053849562570813740947192335310953795762072280617035007448801679037739989248901896032407781376 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogP6) / ((1 : Rat) - (q11EdgeS002G029082P00LogY ^ 2)))) = N3.frac (81826314341770811103286287473334305188797578992497019916303787741668804602601361561835591704867706227588896637298603293353355625292009150078260351) (36331057603102266446390483466514086241428386984118186285701728913957026924781285406870473596167655476897881036140308517503724400839518869994624450948016203890688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G029082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G029082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G029082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G029082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((9898690701 : Int) * 1099511627776 - (1267032409727 : Int) * 8589934592) * (1099511627776 : Int) = (1 : Int) * 8589934592 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G029082P00LogUp - q11EdgeS002G029082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1267032409727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1267032409727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1267032409727 : Int) = (1 : Int) * 1099511627776 * (1267032409727 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G029082P00LogUp - q11EdgeS002G029082P00LogDown) / q11EdgeS002G029082P00LogDown) = N3.frac (1) (1267032409727) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1673400787576674410556076439695922344276748747318541470658923859265925048900309010548078528722316698977690219792018195579331631606617921365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (36331057603102266446390483466514086241428386984118186285701728913957026924781285406870473596167655476897881036140308517503724400839518869994624450948016203890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1998208168170624654551476590658274743278561284126500245713595090267636480862970697377876047789221051229383456987716968462704842046173537849704344802140891213987840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((237307265671219460684965528656606571009919715901428236242756409415755203829160592401876558933008428624304367158560214531010151854049297912 : Int) * 36331057603102266446390483466514086241428386984118186285701728913957026924781285406870473596167655476897881036140308517503724400839518869994624450948016203890688 - (81826314341770811103286287473334305188797578992497019916303787741668804602601361561835591704867706227588896637298603293353355625292009150078260351 : Int) * 1673400787576674410556076439695922344276748747318541470658923859265925048900309010548078528722316698977690219792018195579331631606617921365) * (1998208168170624654551476590658274743278561284126500245713595090267636480862970697377876047789221051229383456987716968462704842046173537849704344802140891213987840 : Int) = (283368646740721426891287934664496867832053390167428947674334616893650177313307865940262352391276234710895952734723304533461166315182748104740460205378420562172087 : Int) * 1673400787576674410556076439695922344276748747318541470658923859265925048900309010548078528722316698977690219792018195579331631606617921365 * 36331057603102266446390483466514086241428386984118186285701728913957026924781285406870473596167655476897881036140308517503724400839518869994624450948016203890688 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogP6) / ((1 : Rat) - (q11EdgeS002G029082P00LogY ^ 2))))) = N3.frac (283368646740721426891287934664496867832053390167428947674334616893650177313307865940262352391276234710895952734723304533461166315182748104740460205378420562172087) (1998208168170624654551476590658274743278561284126500245713595090267636480862970697377876047789221051229383456987716968462704842046173537849704344802140891213987840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G029082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1998208168170624654551476590658274743278561284126500245713595090267636480862970697377876047789221051229383456987716968462704842046173537849704344802140891213987840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (190563980881750550704143199029757952049118164456033730098113545443309448324486798990047077921793084261835427950641342970152363018624643120737490158285225984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((283368646740721426891287934664496867832053390167428947674334616893650177313307865940262352391276234710895952734723304533461166315182748104740460205378420562172087 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1998208168170624654551476590658274743278561284126500245713595090267636480862970697377876047789221051229383456987716968462704842046173537849704344802140891213987840) * (190563980881750550704143199029757952049118164456033730098113545443309448324486798990047077921793084261835427950641342970152363018624643120737490158285225984000000000000000000000 : Int) = (291201912176071594732733025365074389037163792890489029252178738323804529460012396411577697645443152916210005387324541408525785115911957780419314115175454555693154969241286817031 : Int) * 1998208168170624654551476590658274743278561284126500245713595090267636480862970697377876047789221051229383456987716968462704842046173537849704344802140891213987840 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogP6) / ((1 : Rat) - (q11EdgeS002G029082P00LogY ^ 2))))) + ((q11EdgeS002G029082P00LogK : Rat) * L2.lo)) = N3.frac (291201912176071594732733025365074389037163792890489029252178738323804529460012396411577697645443152916210005387324541408525785115911957780419314115175454555693154969241286817031) (190563980881750550704143199029757952049118164456033730098113545443309448324486798990047077921793084261835427950641342970152363018624643120737490158285225984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1673400787576674410556076439695922344276748747318541470658923859265925048900309010548078528722316698977690219792018195579331631606617921365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (36331057603102266446390483466514086241428386984118186285701728913957026924781285406870473596167655476897881036140308517503724400839518869994624450948016203890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1998208168170624654551476590658274743278561284126500245713595090267636480862970697377876047789221051229383456987716968462704842046173537849704344802140891213987840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((237307265671219460684965528656606571009919715901428236242756409415755203829160592401876558933008428624304367158560214531010151854049297912 : Int) * 36331057603102266446390483466514086241428386984118186285701728913957026924781285406870473596167655476897881036140308517503724400839518869994624450948016203890688 + (81826314341770811103286287473334305188797578992497019916303787741668804602601361561835591704867706227588896637298603293353355625292009150078260351 : Int) * 1673400787576674410556076439695922344276748747318541470658923859265925048900309010548078528722316698977690219792018195579331631606617921365) * (1998208168170624654551476590658274743278561284126500245713595090267636480862970697377876047789221051229383456987716968462704842046173537849704344802140891213987840 : Int) = (283368646740730427785865529453718229323675456940999715408023791565840970729959449508768638541048036625983488182408339312091269161545016973859242326384929170810697 : Int) * 1673400787576674410556076439695922344276748747318541470658923859265925048900309010548078528722316698977690219792018195579331631606617921365 * 36331057603102266446390483466514086241428386984118186285701728913957026924781285406870473596167655476897881036140308517503724400839518869994624450948016203890688 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogP6) / ((1 : Rat) - (q11EdgeS002G029082P00LogY ^ 2))))) = N3.frac (283368646740730427785865529453718229323675456940999715408023791565840970729959449508768638541048036625983488182408339312091269161545016973859242326384929170810697) (1998208168170624654551476590658274743278561284126500245713595090267636480862970697377876047789221051229383456987716968462704842046173537849704344802140891213987840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1998208168170624654551476590658274743278561284126500245713595090267636480862970697377876047789221051229383456987716968462704842046173537849704344802140891213987840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1267032409727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1998208168170624654551476590658274743278561284126500245713595090267636480862970697377876047789221051229383456987716968462704842046173537849704344802140891213987840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((283368646740730427785865529453718229323675456940999715408023791565840970729959449508768638541048036625983488182408339312091269161545016973859242326384929170810697 : Int) * 1267032409727 + (1 : Int) * 1998208168170624654551476590658274743278561284126500245713595090267636480862970697377876047789221051229383456987716968462704842046173537849704344802140891213987840) * (1998208168170624654551476590658274743278561284126500245713595090267636480862970697377876047789221051229383456987716968462704842046173537849704344802140891213987840 : Int) = (283368646742307505177754160607626180972422268037478645030246515949489845857789667672454459534422709006290244985143265456667438137310995187810600989939893214668617 : Int) * 1998208168170624654551476590658274743278561284126500245713595090267636480862970697377876047789221051229383456987716968462704842046173537849704344802140891213987840 * 1267032409727 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogP6) / ((1 : Rat) - (q11EdgeS002G029082P00LogY ^ 2))))) + ((q11EdgeS002G029082P00LogUp - q11EdgeS002G029082P00LogDown) / q11EdgeS002G029082P00LogDown)) = N3.frac (283368646742307505177754160607626180972422268037478645030246515949489845857789667672454459534422709006290244985143265456667438137310995187810600989939893214668617) (1998208168170624654551476590658274743278561284126500245713595090267636480862970697377876047789221051229383456987716968462704842046173537849704344802140891213987840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G029082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1998208168170624654551476590658274743278561284126500245713595090267636480862970697377876047789221051229383456987716968462704842046173537849704344802140891213987840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (190563980881750550704143199029757952049118164456033730098113545443309448324486798990047077921793084261835427950641342970152363018624643120737490158285225984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((283368646742307505177754160607626180972422268037478645030246515949489845857789667672454459534422709006290244985143265456667438137310995187810600989939893214668617 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1998208168170624654551476590658274743278561284126500245713595090267636480862970697377876047789221051229383456987716968462704842046173537849704344802140891213987840) * (190563980881750550704143199029757952049118164456033730098113545443309448324486798990047077921793084261835427950641342970152363018624643120737490158285225984000000000000000000000 : Int) = (291201912176222854945675400765567110828380817793916749020938372496634411989834649821223482033496323663027598422640856394341313865006318229256170048236464890489673170077876800249 : Int) * 1998208168170624654551476590658274743278561284126500245713595090267636480862970697377876047789221051229383456987716968462704842046173537849704344802140891213987840 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogP6) / ((1 : Rat) - (q11EdgeS002G029082P00LogY ^ 2))))) + ((q11EdgeS002G029082P00LogUp - q11EdgeS002G029082P00LogDown) / q11EdgeS002G029082P00LogDown)) + ((q11EdgeS002G029082P00LogK : Rat) * L2.hi)) = N3.frac (291201912176222854945675400765567110828380817793916749020938372496634411989834649821223482033496323663027598422640856394341313865006318229256170048236464890489673170077876800249) (190563980881750550704143199029757952049118164456033730098113545443309448324486798990047077921793084261835427950641342970152363018624643120737490158285225984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (190563980881750550704143199029757952049118164456033730098113545443309448324486798990047077921793084261835427950641342970152363018624643120737490158285225984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1680170024716 : Int) * 190563980881750550704143199029757952049118164456033730098113545443309448324486798990047077921793084261835427950641342970152363018624643120737490158285225984000000000000000000000 ≤ (291201912176071594732733025365074389037163792890489029252178738323804529460012396411577697645443152916210005387324541408525785115911957780419314115175454555693154969241286817031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126099191776586470954312635716242059252983667456015816444646987630666432509252840576899272529842764721433435468573173976378537355639831212122288655970247667510479898644689453056 rfl
  have hInt114 : (291201912176071594732733025365074389037163792890489029252178738323804529460012396411577697645443152916210005387324541408525785115911957780419314115175454555693154969241286817031 : Int) * 1099511627776 < ((1680170024716 : Int)+1) * 190563980881750550704143199029757952049118164456033730098113545443309448324486798990047077921793084261835427950641342970152363018624643120737490158285225984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64464789105164079749830563313515892796134497000017913653466557812643015815233958413147805391950319540401992482068168993773825662984811908615201502314978316489520101355310546943 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogP6) / ((1 : Rat) - (q11EdgeS002G029082P00LogY ^ 2))))) + ((q11EdgeS002G029082P00LogK : Rat) * L2.lo))) = N3.frac (1680170024716) 1099511627776 := root129_rdn_cert (1680170024716 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (190563980881750550704143199029757952049118164456033730098113545443309448324486798990047077921793084261835427950641342970152363018624643120737490158285225984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1680170024718 : Int)-1) * 190563980881750550704143199029757952049118164456033730098113545443309448324486798990047077921793084261835427950641342970152363018624643120737490158285225984000000000000000000000 < (291201912176222854945675400765567110828380817793916749020938372496634411989834649821223482033496323663027598422640856394341313865006318229256170048236464890489673170077876800249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101847573844851479333981885788221578855606867908861768196992894887087694572768573671522010079526970474560152621906196781091517259300620913299566028963482422560417327764392116223 rfl
  have hInt118 : (291201912176222854945675400765567110828380817793916749020938372496634411989834649821223482033496323663027598422640856394341313865006318229256170048236464890489673170077876800249 : Int) * 1099511627776 ≤ (1680170024718 : Int) * 190563980881750550704143199029757952049118164456033730098113545443309448324486798990047077921793084261835427950641342970152363018624643120737490158285225984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88716407036899071370161313241536373193511296547171961901120650556221753751718225318525067842266113787275275328735146189060845759324022207437924129321743561439582672235607883776 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogP6) / ((1 : Rat) - (q11EdgeS002G029082P00LogY ^ 2))))) + ((q11EdgeS002G029082P00LogUp - q11EdgeS002G029082P00LogDown) / q11EdgeS002G029082P00LogDown)) + ((q11EdgeS002G029082P00LogK : Rat) * L2.hi))) = N3.frac (1680170024718) 1099511627776 := root129_rup_cert (1680170024718 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G029082P00LogPositive.lo = N3.frac (420042506179) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G029082P00LogPositive.hi = N3.frac (840085012359) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1680170024716 : Int) * 274877906944 = (420042506179 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogP6) / ((1 : Rat) - (q11EdgeS002G029082P00LogY ^ 2))))) + ((q11EdgeS002G029082P00LogK : Rat) * L2.lo))) = q11EdgeS002G029082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1680170024718 : Int) * 549755813888 = (840085012359 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G029082P00LogY * q11EdgeS002G029082P00LogP6) / ((1 : Rat) - (q11EdgeS002G029082P00LogY ^ 2))))) + ((q11EdgeS002G029082P00LogUp - q11EdgeS002G029082P00LogDown) / q11EdgeS002G029082P00LogDown)) + ((q11EdgeS002G029082P00LogK : Rat) * L2.hi))) = q11EdgeS002G029082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G029082P00LogValue : QI := ⟨((420042506179 : Rat) / 274877906944), ((840085012359 : Rat) / 549755813888)⟩
theorem q11EdgeS002G029082P00LogValue_exact : logI q11EdgeS002G029082P00LogArgument = q11EdgeS002G029082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G029082P00LogArgument q11EdgeS002G029082P00LogK q11EdgeS002G029082P00LogPositive q11EdgeS002G029082P00LogValue q11EdgeS002G029082P00LogK_exact q11EdgeS002G029082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P00LogArgument = N3.frac (1783371505303596065703256725526312267921) (386895728095051713413007314598025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (386895728095051713413007314598025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386895728095051713413007314598024999999 rfl
  have hInt7 : (0 : Int) * 386895728095051713413007314598025000000 < (1783371505303596065703256725526312267921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1783371505303596065703256725526312267920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G029082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082P00LogPositive.lo = N3.frac (420042506179) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G029082P00LogPositive.hi = N3.frac (840085012359) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G029082P00LogValue.lo = N3.frac (420042506179) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G029082P00LogValue.hi = N3.frac (840085012359) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (420042506179 : Int) * 274877906944 = (420042506179 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G029082P00LogPositive.lo = q11EdgeS002G029082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (840085012359 : Int) * 549755813888 = (840085012359 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G029082P00LogPositive.hi = q11EdgeS002G029082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G029082P00AtanMagnitude : Rat := ((42061793746980829911 : Rat) / 3765237321875000000)
def q11EdgeS002G029082P00AtanReduced : Rat := ((3765237321875000000 : Rat) / 42061793746980829911)
def q11EdgeS002G029082P00AtanRatio : Rat := ((3765237321875000000 : Rat) / 42061793746980829911)
def q11EdgeS002G029082P00AtanDown : Rat := ((98424766229 : Rat) / 1099511627776)
def q11EdgeS002G029082P00AtanUp : Rat := ((49212383115 : Rat) / 549755813888)
def q11EdgeS002G029082P00AtanIndex : Nat := 0
theorem q11EdgeS002G029082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G029082P00AtanArgument = q11EdgeS002G029082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G029082P00AtanArgument = N3.frac (42061793746980829911) (3765237321875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt5 : (0 : Int) * 3765237321875000000 ≤ (42061793746980829911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42061793746980829911 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G029082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G029082P00AtanMagnitude = N3.frac (42061793746980829911) (3765237321875000000) := rfl
  have hInt8 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (42061793746980829911 : Int) * 3765237321875000000 = (42061793746980829911 : Int) * 3765237321875000000 := rfl
  have hBridge11 : q11EdgeS002G029082P00AtanArgument = q11EdgeS002G029082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G029082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G029082P00AtanMagnitude = q11EdgeS002G029082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G029082P00AtanMagnitude = N3.frac (42061793746980829911) (3765237321875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt5 : (1 : Int) * 3765237321875000000 < (42061793746980829911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38296556425105829910 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G029082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42061793746980829911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (42061793746980829911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3765237321875000000 * (42061793746980829911 : Int) = (3765237321875000000 : Int) * 1 * (42061793746980829911 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G029082P00AtanMagnitude) = N3.frac (3765237321875000000) (42061793746980829911) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G029082P00AtanReduced = N3.frac (3765237321875000000) (42061793746980829911) := rfl
  have hInt14 : (42061793746980829911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (42061793746980829911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3765237321875000000 : Int) * 42061793746980829911 = (3765237321875000000 : Int) * 42061793746980829911 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G029082P00AtanMagnitude) = q11EdgeS002G029082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G029082P00AtanIndex_exact : atIdx q11EdgeS002G029082P00AtanReduced = q11EdgeS002G029082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G029082P00AtanReduced = N3.frac (3765237321875000000) (42061793746980829911) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (42061793746980829911 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42061793746980829910 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3765237321875000000 : Int) * 8 < (1 : Int) * 42061793746980829911 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11939895171980829910 rfl
  have hBridge13 : q11EdgeS002G029082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G029082P00AtanIndex]
theorem q11EdgeS002G029082P00AtanRatio_exact : (q11EdgeS002G029082P00AtanReduced - (q11EdgeS002G029082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G029082P00AtanReduced * ((q11EdgeS002G029082P00AtanIndex : Rat) / 4)) = q11EdgeS002G029082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G029082P00AtanReduced = N3.frac (3765237321875000000) (42061793746980829911) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G029082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G029082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G029082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G029082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (42061793746980829911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42061793746980829911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3765237321875000000 : Int) * 1 - (0 : Int) * 42061793746980829911) * (42061793746980829911 : Int) = (3765237321875000000 : Int) * 42061793746980829911 * 1 := rfl
  have hBridge16 : (q11EdgeS002G029082P00AtanReduced - ((q11EdgeS002G029082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (3765237321875000000) (42061793746980829911) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (42061793746980829911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3765237321875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 42061793746980829911 * 1 := rfl
  have hBridge22 : (q11EdgeS002G029082P00AtanReduced * ((q11EdgeS002G029082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G029082P00AtanReduced * ((q11EdgeS002G029082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (42061793746980829911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42061793746980829911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3765237321875000000 : Int) * 1 * (42061793746980829911 : Int) = (3765237321875000000 : Int) * 42061793746980829911 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G029082P00AtanReduced - ((q11EdgeS002G029082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082P00AtanReduced * ((q11EdgeS002G029082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3765237321875000000) (42061793746980829911) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G029082P00AtanRatio = N3.frac (3765237321875000000) (42061793746980829911) := rfl
  have hInt35 : (42061793746980829911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (42061793746980829911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3765237321875000000 : Int) * 42061793746980829911 = (3765237321875000000 : Int) * 42061793746980829911 := rfl
  have hBridge38 : ((q11EdgeS002G029082P00AtanReduced - ((q11EdgeS002G029082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082P00AtanReduced * ((q11EdgeS002G029082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G029082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G029082P00AtanDown_exact : rdn q11EdgeS002G029082P00AtanRatio = q11EdgeS002G029082P00AtanDown := by
  have hBridge1 : q11EdgeS002G029082P00AtanRatio = N3.frac (3765237321875000000) (42061793746980829911) := rfl
  have hInt2 : 0 < (42061793746980829911 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (98424766229 : Int) * 42061793746980829911 ≤ (3765237321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18725943865414124381 rfl
  have hInt4 : (3765237321875000000 : Int) * 1099511627776 < ((98424766229 : Int)+1) * 42061793746980829911 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23335849881566705529 rfl
  have hBridge5 : (rdn q11EdgeS002G029082P00AtanRatio) = N3.frac (98424766229) 1099511627776 := root129_rdn_cert (98424766229 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082P00AtanDown = N3.frac (98424766229) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (98424766229 : Int) * 1099511627776 = (98424766229 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G029082P00AtanRatio) = q11EdgeS002G029082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G029082P00AtanUp_exact : rup q11EdgeS002G029082P00AtanRatio = q11EdgeS002G029082P00AtanUp := by
  have hBridge1 : q11EdgeS002G029082P00AtanRatio = N3.frac (3765237321875000000) (42061793746980829911) := rfl
  have hInt2 : 0 < (42061793746980829911 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((98424766230 : Int)-1) * 42061793746980829911 < (3765237321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18725943865414124380 rfl
  have hInt4 : (3765237321875000000 : Int) * 1099511627776 ≤ (98424766230 : Int) * 42061793746980829911 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23335849881566705530 rfl
  have hBridge5 : (rup q11EdgeS002G029082P00AtanRatio) = N3.frac (98424766230) 1099511627776 := root129_rup_cert (98424766230 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082P00AtanUp = N3.frac (49212383115) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (98424766230 : Int) * 549755813888 = (49212383115 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G029082P00AtanRatio) = q11EdgeS002G029082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G029082P00AtanH0 : Rat := ((8923710550689634404698040227863504690603090402910188559560515161423911827334985299782409890382517215611899853592763386655293 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G029082P00AtanH1 : Rat := ((2455270961389938029983558974159062475830156746265359663217002737709778834765776317232866931484383067 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G029082P00AtanH2 : Rat := ((1217460099282307661676579654015532277611068290763526495881634923362195273293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G029082P00AtanH3 : Rat := ((143792797401949889237559253568496810037943620708495 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G029082P00AtanH4 : Rat := ((13210997104295821231843967 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G029082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082P00AtanP1 : Rat := ((9687434607233298880441 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G029082P00AtanP2 : Rat := ((93846389269421379745371426010989024012354481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G029082P00AtanP3 : Rat := ((909130759172480378560986284218259700854512200656145533169729606121 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G029082P00AtanP4 : Rat := ((8807144778907768289589575453723624926120345579838817612693158889663915376585721200779361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G029082P00AtanP5 : Rat := ((85318639122105175206508231889599060551524270316826121184573249030154414738074271166597590783954510097959378201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G029082P00AtanP6 : Rat := ((826518737273530515977263057708413464018218597606680201025965709617972595606544449043346081122779446361767087177095354179989800666641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G029082P00AtanH6_exact : hsum (-q11EdgeS002G029082P00AtanDown ^ 2) 6 0 = q11EdgeS002G029082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G029082P00AtanDown = N3.frac (98424766229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98424766229 : Int) * (98424766229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9687434607233298880441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanDown) = N3.frac (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P00AtanDown ^ 2) = (q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanDown) := pow_two q11EdgeS002G029082P00AtanDown
  have hBridge8 : (q11EdgeS002G029082P00AtanDown ^ 2) = N3.frac (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P00AtanDown ^ 2)) = N3.frac (-9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G029082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G029082P00AtanH5_exact : hsum (-q11EdgeS002G029082P00AtanDown ^ 2) 5 1 = q11EdgeS002G029082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G029082P00AtanDown = N3.frac (98424766229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98424766229 : Int) * (98424766229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9687434607233298880441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanDown) = N3.frac (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P00AtanDown ^ 2) = (q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanDown) := pow_two q11EdgeS002G029082P00AtanDown
  have hBridge8 : (q11EdgeS002G029082P00AtanDown ^ 2) = N3.frac (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P00AtanDown ^ 2)) = N3.frac (-9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9687434607233298880441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P00AtanDown ^ 2)) * q11EdgeS002G029082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082P00AtanDown ^ 2)) * q11EdgeS002G029082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082P00AtanDown ^ 2)) * q11EdgeS002G029082P00AtanH6)) = q11EdgeS002G029082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P00AtanDown ^ 2) 5 0 q11EdgeS002G029082P00AtanH6 q11EdgeS002G029082P00AtanH5 q11EdgeS002G029082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4e1aeab25a6b95ec : q11EdgeS002G029082P00AtanH4 = N3.frac (13210997104295821231843967) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G029082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P00AtanH4_exact : hsum (-q11EdgeS002G029082P00AtanDown ^ 2) 4 2 = q11EdgeS002G029082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G029082P00AtanDown = N3.frac (98424766229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98424766229 : Int) * (98424766229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9687434607233298880441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanDown) = N3.frac (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P00AtanDown ^ 2) = (q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanDown) := pow_two q11EdgeS002G029082P00AtanDown
  have hBridge8 : (q11EdgeS002G029082P00AtanDown ^ 2) = N3.frac (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P00AtanDown ^ 2)) = N3.frac (-9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P00AtanH4 = N3.frac (13210997104295821231843967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e1aeab25a6b95ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9687434607233298880441 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9687434607233298880441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P00AtanDown ^ 2)) * q11EdgeS002G029082P00AtanH5) = N3.frac (-9687434607233298880441) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9687434607233298880441 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13210997104295821231843967 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082P00AtanDown ^ 2)) * q11EdgeS002G029082P00AtanH5)) = N3.frac (13210997104295821231843967) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13210997104295821231843967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13210997104295821231843967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082P00AtanDown ^ 2)) * q11EdgeS002G029082P00AtanH5)) = q11EdgeS002G029082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P00AtanDown ^ 2) 4 1 q11EdgeS002G029082P00AtanH5 q11EdgeS002G029082P00AtanH4 q11EdgeS002G029082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e066cb3c2537d514 : q11EdgeS002G029082P00AtanH3 = N3.frac (143792797401949889237559253568496810037943620708495) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G029082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P00AtanH3_exact : hsum (-q11EdgeS002G029082P00AtanDown ^ 2) 3 3 = q11EdgeS002G029082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G029082P00AtanDown = N3.frac (98424766229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98424766229 : Int) * (98424766229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9687434607233298880441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanDown) = N3.frac (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P00AtanDown ^ 2) = (q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanDown) := pow_two q11EdgeS002G029082P00AtanDown
  have hBridge8 : (q11EdgeS002G029082P00AtanDown ^ 2) = N3.frac (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P00AtanDown ^ 2)) = N3.frac (-9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P00AtanH3 = N3.frac (143792797401949889237559253568496810037943620708495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e066cb3c2537d514
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P00AtanH4 = N3.frac (13210997104295821231843967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e1aeab25a6b95ec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9687434607233298880441 : Int) * (13210997104295821231843967 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-127980670544214237800792124345029843999100149447 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P00AtanDown ^ 2)) * q11EdgeS002G029082P00AtanH4) = N3.frac (-127980670544214237800792124345029843999100149447) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-127980670544214237800792124345029843999100149447 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143792797401949889237559253568496810037943620708495 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082P00AtanDown ^ 2)) * q11EdgeS002G029082P00AtanH4)) = N3.frac (143792797401949889237559253568496810037943620708495) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143792797401949889237559253568496810037943620708495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143792797401949889237559253568496810037943620708495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082P00AtanDown ^ 2)) * q11EdgeS002G029082P00AtanH4)) = q11EdgeS002G029082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P00AtanDown ^ 2) 3 2 q11EdgeS002G029082P00AtanH4 q11EdgeS002G029082P00AtanH3 q11EdgeS002G029082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7bfed35dd80fc4df : q11EdgeS002G029082P00AtanH2 = N3.frac (1217460099282307661676579654015532277611068290763526495881634923362195273293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G029082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P00AtanH2_exact : hsum (-q11EdgeS002G029082P00AtanDown ^ 2) 2 4 = q11EdgeS002G029082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G029082P00AtanDown = N3.frac (98424766229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98424766229 : Int) * (98424766229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9687434607233298880441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanDown) = N3.frac (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P00AtanDown ^ 2) = (q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanDown) := pow_two q11EdgeS002G029082P00AtanDown
  have hBridge8 : (q11EdgeS002G029082P00AtanDown ^ 2) = N3.frac (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P00AtanDown ^ 2)) = N3.frac (-9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P00AtanH2 = N3.frac (1217460099282307661676579654015532277611068290763526495881634923362195273293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7bfed35dd80fc4df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P00AtanH3 = N3.frac (143792797401949889237559253568496810037943620708495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e066cb3c2537d514
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9687434607233298880441 : Int) * (143792797401949889237559253568496810037943620708495 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1392983321822535744929102799862050771475609954255488419327634826718046295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P00AtanDown ^ 2)) * q11EdgeS002G029082P00AtanH3) = N3.frac (-1392983321822535744929102799862050771475609954255488419327634826718046295) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1392983321822535744929102799862050771475609954255488419327634826718046295 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217460099282307661676579654015532277611068290763526495881634923362195273293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082P00AtanDown ^ 2)) * q11EdgeS002G029082P00AtanH3)) = N3.frac (1217460099282307661676579654015532277611068290763526495881634923362195273293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217460099282307661676579654015532277611068290763526495881634923362195273293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217460099282307661676579654015532277611068290763526495881634923362195273293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082P00AtanDown ^ 2)) * q11EdgeS002G029082P00AtanH3)) = q11EdgeS002G029082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P00AtanDown ^ 2) 2 3 q11EdgeS002G029082P00AtanH3 q11EdgeS002G029082P00AtanH2 q11EdgeS002G029082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ffd8081af31c84ad : q11EdgeS002G029082P00AtanH1 = N3.frac (2455270961389938029983558974159062475830156746265359663217002737709778834765776317232866931484383067) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G029082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P00AtanH1_exact : hsum (-q11EdgeS002G029082P00AtanDown ^ 2) 1 5 = q11EdgeS002G029082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G029082P00AtanDown = N3.frac (98424766229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98424766229 : Int) * (98424766229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9687434607233298880441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanDown) = N3.frac (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P00AtanDown ^ 2) = (q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanDown) := pow_two q11EdgeS002G029082P00AtanDown
  have hBridge8 : (q11EdgeS002G029082P00AtanDown ^ 2) = N3.frac (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P00AtanDown ^ 2)) = N3.frac (-9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P00AtanH1 = N3.frac (2455270961389938029983558974159062475830156746265359663217002737709778834765776317232866931484383067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ffd8081af31c84ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P00AtanH2 = N3.frac (1217460099282307661676579654015532277611068290763526495881634923362195273293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7bfed35dd80fc4df
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9687434607233298880441 : Int) * (1217460099282307661676579654015532277611068290763526495881634923362195273293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-11794065098713115182691096466770216535966977056574286071830319324884948510863518043654278927362213 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P00AtanDown ^ 2)) * q11EdgeS002G029082P00AtanH2) = N3.frac (-11794065098713115182691096466770216535966977056574286071830319324884948510863518043654278927362213) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-11794065098713115182691096466770216535966977056574286071830319324884948510863518043654278927362213 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2455270961389938029983558974159062475830156746265359663217002737709778834765776317232866931484383067 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082P00AtanDown ^ 2)) * q11EdgeS002G029082P00AtanH2)) = N3.frac (2455270961389938029983558974159062475830156746265359663217002737709778834765776317232866931484383067) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2455270961389938029983558974159062475830156746265359663217002737709778834765776317232866931484383067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2455270961389938029983558974159062475830156746265359663217002737709778834765776317232866931484383067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082P00AtanDown ^ 2)) * q11EdgeS002G029082P00AtanH2)) = q11EdgeS002G029082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P00AtanDown ^ 2) 1 4 q11EdgeS002G029082P00AtanH2 q11EdgeS002G029082P00AtanH1 q11EdgeS002G029082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fd5a580ba2e35d6c : q11EdgeS002G029082P00AtanH0 = N3.frac (8923710550689634404698040227863504690603090402910188559560515161423911827334985299782409890382517215611899853592763386655293) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G029082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P00AtanH0_exact : hsum (-q11EdgeS002G029082P00AtanDown ^ 2) 0 6 = q11EdgeS002G029082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G029082P00AtanDown = N3.frac (98424766229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98424766229 : Int) * (98424766229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9687434607233298880441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanDown) = N3.frac (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P00AtanDown ^ 2) = (q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanDown) := pow_two q11EdgeS002G029082P00AtanDown
  have hBridge8 : (q11EdgeS002G029082P00AtanDown ^ 2) = N3.frac (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P00AtanDown ^ 2)) = N3.frac (-9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P00AtanH0 = N3.frac (8923710550689634404698040227863504690603090402910188559560515161423911827334985299782409890382517215611899853592763386655293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fd5a580ba2e35d6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P00AtanH1 = N3.frac (2455270961389938029983558974159062475830156746265359663217002737709778834765776317232866931484383067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ffd8081af31c84ad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9687434607233298880441 : Int) * (2455270961389938029983558974159062475830156746265359663217002737709778834765776317232866931484383067 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-23785276881503858459719703126931453949340169243070912397719508989432182953369439609311258733160370313504637292806677892547 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P00AtanDown ^ 2)) * q11EdgeS002G029082P00AtanH1) = N3.frac (-23785276881503858459719703126931453949340169243070912397719508989432182953369439609311258733160370313504637292806677892547) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-23785276881503858459719703126931453949340169243070912397719508989432182953369439609311258733160370313504637292806677892547 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8923710550689634404698040227863504690603090402910188559560515161423911827334985299782409890382517215611899853592763386655293 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082P00AtanDown ^ 2)) * q11EdgeS002G029082P00AtanH1)) = N3.frac (8923710550689634404698040227863504690603090402910188559560515161423911827334985299782409890382517215611899853592763386655293) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8923710550689634404698040227863504690603090402910188559560515161423911827334985299782409890382517215611899853592763386655293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8923710550689634404698040227863504690603090402910188559560515161423911827334985299782409890382517215611899853592763386655293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082P00AtanDown ^ 2)) * q11EdgeS002G029082P00AtanH1)) = q11EdgeS002G029082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P00AtanDown ^ 2) 0 5 q11EdgeS002G029082P00AtanH1 q11EdgeS002G029082P00AtanH0 q11EdgeS002G029082P00AtanH1_exact hBridge33
theorem q11EdgeS002G029082P00AtanP0_exact : (q11EdgeS002G029082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G029082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G029082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bdfecb5ce51c0e1b : q11EdgeS002G029082P00AtanP1 = N3.frac (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G029082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P00AtanP1_exact : (q11EdgeS002G029082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G029082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G029082P00AtanP1 = N3.frac (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bdfecb5ce51c0e1b
  have hBridge2 : q11EdgeS002G029082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082P00AtanDown = N3.frac (98424766229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98424766229 : Int) * (98424766229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9687434607233298880441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanDown) = N3.frac (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P00AtanDown ^ 2) = (q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanDown) := pow_two q11EdgeS002G029082P00AtanDown
  have hBridge10 : (q11EdgeS002G029082P00AtanDown ^ 2) = N3.frac (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9687434607233298880441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9687434607233298880441 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P00AtanP0 * (q11EdgeS002G029082P00AtanDown ^ 2)) = N3.frac (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9687434607233298880441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9687434607233298880441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P00AtanP0 * (q11EdgeS002G029082P00AtanDown ^ 2)) = q11EdgeS002G029082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P00AtanDown ^ 2) 0 q11EdgeS002G029082P00AtanP0 q11EdgeS002G029082P00AtanP1 q11EdgeS002G029082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_42e024bb96746d2d : q11EdgeS002G029082P00AtanP2 = N3.frac (93846389269421379745371426010989024012354481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G029082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P00AtanP2_exact : (q11EdgeS002G029082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G029082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G029082P00AtanP2 = N3.frac (93846389269421379745371426010989024012354481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_42e024bb96746d2d
  have hBridge2 : q11EdgeS002G029082P00AtanP1 = N3.frac (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bdfecb5ce51c0e1b
  have hBridge3 : q11EdgeS002G029082P00AtanDown = N3.frac (98424766229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98424766229 : Int) * (98424766229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9687434607233298880441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanDown) = N3.frac (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P00AtanDown ^ 2) = (q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanDown) := pow_two q11EdgeS002G029082P00AtanDown
  have hBridge10 : (q11EdgeS002G029082P00AtanDown ^ 2) = N3.frac (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9687434607233298880441 : Int) * (9687434607233298880441 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (93846389269421379745371426010989024012354481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P00AtanP1 * (q11EdgeS002G029082P00AtanDown ^ 2)) = N3.frac (93846389269421379745371426010989024012354481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93846389269421379745371426010989024012354481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (93846389269421379745371426010989024012354481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P00AtanP1 * (q11EdgeS002G029082P00AtanDown ^ 2)) = q11EdgeS002G029082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P00AtanDown ^ 2) 1 q11EdgeS002G029082P00AtanP1 q11EdgeS002G029082P00AtanP2 q11EdgeS002G029082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3751f987f74bea46 : q11EdgeS002G029082P00AtanP3 = N3.frac (909130759172480378560986284218259700854512200656145533169729606121) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G029082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P00AtanP3_exact : (q11EdgeS002G029082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G029082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G029082P00AtanP3 = N3.frac (909130759172480378560986284218259700854512200656145533169729606121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3751f987f74bea46
  have hBridge2 : q11EdgeS002G029082P00AtanP2 = N3.frac (93846389269421379745371426010989024012354481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_42e024bb96746d2d
  have hBridge3 : q11EdgeS002G029082P00AtanDown = N3.frac (98424766229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98424766229 : Int) * (98424766229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9687434607233298880441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanDown) = N3.frac (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P00AtanDown ^ 2) = (q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanDown) := pow_two q11EdgeS002G029082P00AtanDown
  have hBridge10 : (q11EdgeS002G029082P00AtanDown ^ 2) = N3.frac (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (93846389269421379745371426010989024012354481 : Int) * (9687434607233298880441 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (909130759172480378560986284218259700854512200656145533169729606121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P00AtanP2 * (q11EdgeS002G029082P00AtanDown ^ 2)) = N3.frac (909130759172480378560986284218259700854512200656145533169729606121) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (909130759172480378560986284218259700854512200656145533169729606121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (909130759172480378560986284218259700854512200656145533169729606121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P00AtanP2 * (q11EdgeS002G029082P00AtanDown ^ 2)) = q11EdgeS002G029082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P00AtanDown ^ 2) 2 q11EdgeS002G029082P00AtanP2 q11EdgeS002G029082P00AtanP3 q11EdgeS002G029082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_07b453b84dfbcb8a : q11EdgeS002G029082P00AtanP4 = N3.frac (8807144778907768289589575453723624926120345579838817612693158889663915376585721200779361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G029082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P00AtanP4_exact : (q11EdgeS002G029082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G029082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G029082P00AtanP4 = N3.frac (8807144778907768289589575453723624926120345579838817612693158889663915376585721200779361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_07b453b84dfbcb8a
  have hBridge2 : q11EdgeS002G029082P00AtanP3 = N3.frac (909130759172480378560986284218259700854512200656145533169729606121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3751f987f74bea46
  have hBridge3 : q11EdgeS002G029082P00AtanDown = N3.frac (98424766229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98424766229 : Int) * (98424766229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9687434607233298880441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanDown) = N3.frac (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P00AtanDown ^ 2) = (q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanDown) := pow_two q11EdgeS002G029082P00AtanDown
  have hBridge10 : (q11EdgeS002G029082P00AtanDown ^ 2) = N3.frac (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (909130759172480378560986284218259700854512200656145533169729606121 : Int) * (9687434607233298880441 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8807144778907768289589575453723624926120345579838817612693158889663915376585721200779361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P00AtanP3 * (q11EdgeS002G029082P00AtanDown ^ 2)) = N3.frac (8807144778907768289589575453723624926120345579838817612693158889663915376585721200779361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8807144778907768289589575453723624926120345579838817612693158889663915376585721200779361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8807144778907768289589575453723624926120345579838817612693158889663915376585721200779361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P00AtanP3 * (q11EdgeS002G029082P00AtanDown ^ 2)) = q11EdgeS002G029082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P00AtanDown ^ 2) 3 q11EdgeS002G029082P00AtanP3 q11EdgeS002G029082P00AtanP4 q11EdgeS002G029082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a36e1f418a79a82a : q11EdgeS002G029082P00AtanP5 = N3.frac (85318639122105175206508231889599060551524270316826121184573249030154414738074271166597590783954510097959378201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G029082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P00AtanP5_exact : (q11EdgeS002G029082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G029082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G029082P00AtanP5 = N3.frac (85318639122105175206508231889599060551524270316826121184573249030154414738074271166597590783954510097959378201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a36e1f418a79a82a
  have hBridge2 : q11EdgeS002G029082P00AtanP4 = N3.frac (8807144778907768289589575453723624926120345579838817612693158889663915376585721200779361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_07b453b84dfbcb8a
  have hBridge3 : q11EdgeS002G029082P00AtanDown = N3.frac (98424766229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98424766229 : Int) * (98424766229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9687434607233298880441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanDown) = N3.frac (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P00AtanDown ^ 2) = (q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanDown) := pow_two q11EdgeS002G029082P00AtanDown
  have hBridge10 : (q11EdgeS002G029082P00AtanDown ^ 2) = N3.frac (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8807144778907768289589575453723624926120345579838817612693158889663915376585721200779361 : Int) * (9687434607233298880441 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (85318639122105175206508231889599060551524270316826121184573249030154414738074271166597590783954510097959378201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P00AtanP4 * (q11EdgeS002G029082P00AtanDown ^ 2)) = N3.frac (85318639122105175206508231889599060551524270316826121184573249030154414738074271166597590783954510097959378201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85318639122105175206508231889599060551524270316826121184573249030154414738074271166597590783954510097959378201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (85318639122105175206508231889599060551524270316826121184573249030154414738074271166597590783954510097959378201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P00AtanP4 * (q11EdgeS002G029082P00AtanDown ^ 2)) = q11EdgeS002G029082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P00AtanDown ^ 2) 4 q11EdgeS002G029082P00AtanP4 q11EdgeS002G029082P00AtanP5 q11EdgeS002G029082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_73b61038e396d53e : q11EdgeS002G029082P00AtanP6 = N3.frac (826518737273530515977263057708413464018218597606680201025965709617972595606544449043346081122779446361767087177095354179989800666641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G029082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P00AtanP6_exact : (q11EdgeS002G029082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G029082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G029082P00AtanP6 = N3.frac (826518737273530515977263057708413464018218597606680201025965709617972595606544449043346081122779446361767087177095354179989800666641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_73b61038e396d53e
  have hBridge2 : q11EdgeS002G029082P00AtanP5 = N3.frac (85318639122105175206508231889599060551524270316826121184573249030154414738074271166597590783954510097959378201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a36e1f418a79a82a
  have hBridge3 : q11EdgeS002G029082P00AtanDown = N3.frac (98424766229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98424766229 : Int) * (98424766229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9687434607233298880441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanDown) = N3.frac (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P00AtanDown ^ 2) = (q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanDown) := pow_two q11EdgeS002G029082P00AtanDown
  have hBridge10 : (q11EdgeS002G029082P00AtanDown ^ 2) = N3.frac (9687434607233298880441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85318639122105175206508231889599060551524270316826121184573249030154414738074271166597590783954510097959378201 : Int) * (9687434607233298880441 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (826518737273530515977263057708413464018218597606680201025965709617972595606544449043346081122779446361767087177095354179989800666641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P00AtanP5 * (q11EdgeS002G029082P00AtanDown ^ 2)) = N3.frac (826518737273530515977263057708413464018218597606680201025965709617972595606544449043346081122779446361767087177095354179989800666641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (826518737273530515977263057708413464018218597606680201025965709617972595606544449043346081122779446361767087177095354179989800666641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (826518737273530515977263057708413464018218597606680201025965709617972595606544449043346081122779446361767087177095354179989800666641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P00AtanP5 * (q11EdgeS002G029082P00AtanDown ^ 2)) = q11EdgeS002G029082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P00AtanDown ^ 2) 5 q11EdgeS002G029082P00AtanP5 q11EdgeS002G029082P00AtanP6 q11EdgeS002G029082P00AtanP5_exact hBridge19
def q11EdgeS002G029082P00AtanSeries : QI := ⟨((13803616102374907563392606286959102119024365515097607783469560464127556587327027350327198729658707195908103656373008143033622564102219961425545740274242283064051 : Rat) / (45045 * 2 ^ 520)), ((13803616102516090481742145403105047566111322616478335698836376641601493284341784085316198224271753335679805250373306886128909275915691179147072394935934934889741 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G029082P00AtanShifted : QI := ⟨((13803616102374907563392606286959102119024365515097607783469560464127556587327027350327198729658707195908103656373008143033622564102219961425545740274242283064051 : Rat) / (45045 * 2 ^ 520)), ((13803616102516090481742145403105047566111322616478335698836376641601493284341784085316198224271753335679805250373306886128909275915691179147072394935934934889741 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G029082P00AtanPositive : QI := ⟨((4368991512682072635778259470295349749710484443789224672790546717989524245573463308630771974141727780514624236003912757437021175811449990035799408972292833362812946928606936807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4368991512684765486255909180810322507691124023659778286625816082541284436106723477684546454510407107181291284296726760316500917722003814572070161965596337207589739316777812249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G029082P00AtanValue : QI := ⟨((407236426035 : Rat) / 274877906944), ((814472852071 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_536f4dc5fa34cdde : q11EdgeS002G029082P00AtanSeries.lo = N3.frac (13803616102374907563392606286959102119024365515097607783469560464127556587327027350327198729658707195908103656373008143033622564102219961425545740274242283064051) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_57ed36d04c199a12 : q11EdgeS002G029082P00AtanSeries.hi = N3.frac (13803616102516090481742145403105047566111322616478335698836376641601493284341784085316198224271753335679805250373306886128909275915691179147072394935934934889741) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P00AtanSeries_exact : atser q11EdgeS002G029082P00AtanRatio = q11EdgeS002G029082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G029082P00AtanRatio q11EdgeS002G029082P00AtanDown q11EdgeS002G029082P00AtanUp q11EdgeS002G029082P00AtanH0 q11EdgeS002G029082P00AtanP6 q11EdgeS002G029082P00AtanSeries
    q11EdgeS002G029082P00AtanDown_exact q11EdgeS002G029082P00AtanUp_exact q11EdgeS002G029082P00AtanH0_exact q11EdgeS002G029082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P00AtanDown = N3.frac (98424766229) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G029082P00AtanUp = N3.frac (49212383115) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G029082P00AtanH0 = N3.frac (8923710550689634404698040227863504690603090402910188559560515161423911827334985299782409890382517215611899853592763386655293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fd5a580ba2e35d6c
  have hBridge7 : q11EdgeS002G029082P00AtanP6 = N3.frac (826518737273530515977263057708413464018218597606680201025965709617972595606544449043346081122779446361767087177095354179989800666641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_73b61038e396d53e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (98424766229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98424766229 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G029082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (98424766229 : Int) * (8923710550689634404698040227863504690603090402910188559560515161423911827334985299782409890382517215611899853592763386655293 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (878314124846888121015880188761903341293254145931388730257053947741958720376154140204235178027156772335169232280427062097657551730500097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanH0) = N3.frac (878314124846888121015880188761903341293254145931388730257053947741958720376154140204235178027156772335169232280427062097657551730500097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (98424766229 : Int) * (826518737273530515977263057708413464018218597606680201025965709617972595606544449043346081122779446361767087177095354179989800666641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (81349913500035509864559865934188331642469268466457717674743400928119049619502489859588940722452836854882970118751873758407454120218448783666789 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanP6) = N3.frac (81349913500035509864559865934188331642469268466457717674743400928119049619502489859588940722452836854882970118751873758407454120218448783666789) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (81349913500035509864559865934188331642469268466457717674743400928119049619502489859588940722452836854882970118751873758407454120218448783666789 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (81349913500035509864559865934188331642469268466457717674743400928119049619502489859588940722452836854882970118751873758407454120218448783666789 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanP6) / (13 : Rat)) = N3.frac (81349913500035509864559865934188331642469268466457717674743400928119049619502489859588940722452836854882970118751873758407454120218448783666789) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((878314124846888121015880188761903341293254145931388730257053947741958720376154140204235178027156772335169232280427062097657551730500097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (81349913500035509864559865934188331642469268466457717674743400928119049619502489859588940722452836854882970118751873758407454120218448783666789 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13803616102374907563392606286959102119024365515097607783469560464127556587327027350327198729658707195908103656373008143033622564102219961425545740274242283064051 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanH0) - ((q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanP6) / (13 : Rat))) = N3.frac (13803616102374907563392606286959102119024365515097607783469560464127556587327027350327198729658707195908103656373008143033622564102219961425545740274242283064051) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((878314124846888121015880188761903341293254145931388730257053947741958720376154140204235178027156772335169232280427062097657551730500097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (81349913500035509864559865934188331642469268466457717674743400928119049619502489859588940722452836854882970118751873758407454120218448783666789 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13803616102375471318293161533042463518895289440235890095500033016111042559095459215341061881913434147267310254532412482016545514587365725082598854124313093911821 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanH0) + ((q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanP6) / (13 : Rat))) = N3.frac (13803616102375471318293161533042463518895289440235890095500033016111042559095459215341061881913434147267310254532412482016545514587365725082598854124313093911821) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((49212383115 : Int) * 1099511627776 - (98424766229 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G029082P00AtanUp - q11EdgeS002G029082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((13803616102375471318293161533042463518895289440235890095500033016111042559095459215341061881913434147267310254532412482016545514587365725082598854124313093911821 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13803616102516090481742145403105047566111322616478335698836376641601493284341784085316198224271753335679805250373306886128909275915691179147072394935934934889741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanH0) + ((q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G029082P00AtanUp - q11EdgeS002G029082P00AtanDown)) = N3.frac (13803616102516090481742145403105047566111322616478335698836376641601493284341784085316198224271753335679805250373306886128909275915691179147072394935934934889741) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G029082P00AtanSeries.lo = N3.frac (13803616102374907563392606286959102119024365515097607783469560464127556587327027350327198729658707195908103656373008143033622564102219961425545740274242283064051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_536f4dc5fa34cdde
  have hBridge52 : q11EdgeS002G029082P00AtanSeries.hi = N3.frac (13803616102516090481742145403105047566111322616478335698836376641601493284341784085316198224271753335679805250373306886128909275915691179147072394935934934889741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57ed36d04c199a12
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (13803616102374907563392606286959102119024365515097607783469560464127556587327027350327198729658707195908103656373008143033622564102219961425545740274242283064051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13803616102374907563392606286959102119024365515097607783469560464127556587327027350327198729658707195908103656373008143033622564102219961425545740274242283064051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanH0) - ((q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanP6) / (13 : Rat))) = q11EdgeS002G029082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (13803616102516090481742145403105047566111322616478335698836376641601493284341784085316198224271753335679805250373306886128909275915691179147072394935934934889741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13803616102516090481742145403105047566111322616478335698836376641601493284341784085316198224271753335679805250373306886128909275915691179147072394935934934889741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanH0) + ((q11EdgeS002G029082P00AtanDown * q11EdgeS002G029082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G029082P00AtanUp - q11EdgeS002G029082P00AtanDown)) = q11EdgeS002G029082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c71723c9b2753a26 : q11EdgeS002G029082P00AtanShifted.lo = N3.frac (13803616102374907563392606286959102119024365515097607783469560464127556587327027350327198729658707195908103656373008143033622564102219961425545740274242283064051) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_37018104db47ba62 : q11EdgeS002G029082P00AtanShifted.hi = N3.frac (13803616102516090481742145403105047566111322616478335698836376641601493284341784085316198224271753335679805250373306886128909275915691179147072394935934934889741) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P00AtanShifted_exact : atanS q11EdgeS002G029082P00AtanReduced = q11EdgeS002G029082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G029082P00AtanReduced q11EdgeS002G029082P00AtanRatio q11EdgeS002G029082P00AtanIndex q11EdgeS002G029082P00AtanSeries q11EdgeS002G029082P00AtanShifted
    q11EdgeS002G029082P00AtanIndex_exact q11EdgeS002G029082P00AtanRatio_exact q11EdgeS002G029082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P00AtanSeries.lo = N3.frac (13803616102374907563392606286959102119024365515097607783469560464127556587327027350327198729658707195908103656373008143033622564102219961425545740274242283064051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_536f4dc5fa34cdde
  have hBridge5 : q11EdgeS002G029082P00AtanSeries.hi = N3.frac (13803616102516090481742145403105047566111322616478335698836376641601493284341784085316198224271753335679805250373306886128909275915691179147072394935934934889741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57ed36d04c199a12
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13803616102374907563392606286959102119024365515097607783469560464127556587327027350327198729658707195908103656373008143033622564102219961425545740274242283064051 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13803616102374907563392606286959102119024365515097607783469560464127556587327027350327198729658707195908103656373008143033622564102219961425545740274242283064051 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G029082P00AtanSeries.lo) = N3.frac (13803616102374907563392606286959102119024365515097607783469560464127556587327027350327198729658707195908103656373008143033622564102219961425545740274242283064051) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13803616102516090481742145403105047566111322616478335698836376641601493284341784085316198224271753335679805250373306886128909275915691179147072394935934934889741 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13803616102516090481742145403105047566111322616478335698836376641601493284341784085316198224271753335679805250373306886128909275915691179147072394935934934889741 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G029082P00AtanSeries.hi) = N3.frac (13803616102516090481742145403105047566111322616478335698836376641601493284341784085316198224271753335679805250373306886128909275915691179147072394935934934889741) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G029082P00AtanShifted.lo = N3.frac (13803616102374907563392606286959102119024365515097607783469560464127556587327027350327198729658707195908103656373008143033622564102219961425545740274242283064051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c71723c9b2753a26
  have hBridge17 : q11EdgeS002G029082P00AtanShifted.hi = N3.frac (13803616102516090481742145403105047566111322616478335698836376641601493284341784085316198224271753335679805250373306886128909275915691179147072394935934934889741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37018104db47ba62
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (13803616102374907563392606286959102119024365515097607783469560464127556587327027350327198729658707195908103656373008143033622564102219961425545740274242283064051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13803616102374907563392606286959102119024365515097607783469560464127556587327027350327198729658707195908103656373008143033622564102219961425545740274242283064051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G029082P00AtanSeries.lo) = q11EdgeS002G029082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (13803616102516090481742145403105047566111322616478335698836376641601493284341784085316198224271753335679805250373306886128909275915691179147072394935934934889741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13803616102516090481742145403105047566111322616478335698836376641601493284341784085316198224271753335679805250373306886128909275915691179147072394935934934889741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G029082P00AtanSeries.hi) = q11EdgeS002G029082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G029082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0e2ea78dfedd5522 : q11EdgeS002G029082P00AtanPositive.lo = N3.frac (4368991512682072635778259470295349749710484443789224672790546717989524245573463308630771974141727780514624236003912757437021175811449990035799408972292833362812946928606936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_83a31a3e292ca476 : q11EdgeS002G029082P00AtanPositive.hi = N3.frac (4368991512684765486255909180810322507691124023659778286625816082541284436106723477684546454510407107181291284296726760316500917722003814572070161965596337207589739316777812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P00AtanPositive_exact : atanP q11EdgeS002G029082P00AtanMagnitude = q11EdgeS002G029082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G029082P00AtanMagnitude q11EdgeS002G029082P00AtanReduced q11EdgeS002G029082P00AtanShifted q11EdgeS002G029082P00AtanPositive
    q11EdgeS002G029082P00AtanReduced_exact q11EdgeS002G029082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P00AtanMagnitude = N3.frac (42061793746980829911) (3765237321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt7 : (1 : Int) * 3765237321875000000 < (42061793746980829911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38296556425105829910 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G029082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G029082P00AtanShifted.lo = N3.frac (13803616102374907563392606286959102119024365515097607783469560464127556587327027350327198729658707195908103656373008143033622564102219961425545740274242283064051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c71723c9b2753a26
  have hBridge24 : q11EdgeS002G029082P00AtanShifted.hi = N3.frac (13803616102516090481742145403105047566111322616478335698836376641601493284341784085316198224271753335679805250373306886128909275915691179147072394935934934889741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37018104db47ba62
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (13803616102516090481742145403105047566111322616478335698836376641601493284341784085316198224271753335679805250373306886128909275915691179147072394935934934889741 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4368991512682072635778259470295349749710484443789224672790546717989524245573463308630771974141727780514624236003912757437021175811449990035799408972292833362812946928606936807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082P00AtanShifted.hi) = N3.frac (4368991512682072635778259470295349749710484443789224672790546717989524245573463308630771974141727780514624236003912757437021175811449990035799408972292833362812946928606936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (13803616102374907563392606286959102119024365515097607783469560464127556587327027350327198729658707195908103656373008143033622564102219961425545740274242283064051 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4368991512684765486255909180810322507691124023659778286625816082541284436106723477684546454510407107181291284296726760316500917722003814572070161965596337207589739316777812249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082P00AtanShifted.lo) = N3.frac (4368991512684765486255909180810322507691124023659778286625816082541284436106723477684546454510407107181291284296726760316500917722003814572070161965596337207589739316777812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G029082P00AtanPositive.lo = N3.frac (4368991512682072635778259470295349749710484443789224672790546717989524245573463308630771974141727780514624236003912757437021175811449990035799408972292833362812946928606936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e2ea78dfedd5522
  have hBridge46 : q11EdgeS002G029082P00AtanPositive.hi = N3.frac (4368991512684765486255909180810322507691124023659778286625816082541284436106723477684546454510407107181291284296726760316500917722003814572070161965596337207589739316777812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83a31a3e292ca476
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4368991512682072635778259470295349749710484443789224672790546717989524245573463308630771974141727780514624236003912757437021175811449990035799408972292833362812946928606936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4368991512682072635778259470295349749710484443789224672790546717989524245573463308630771974141727780514624236003912757437021175811449990035799408972292833362812946928606936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082P00AtanShifted.hi) = q11EdgeS002G029082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4368991512684765486255909180810322507691124023659778286625816082541284436106723477684546454510407107181291284296726760316500917722003814572070161965596337207589739316777812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4368991512684765486255909180810322507691124023659778286625816082541284436106723477684546454510407107181291284296726760316500917722003814572070161965596337207589739316777812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082P00AtanShifted.lo) = q11EdgeS002G029082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G029082P00AtanValue_exact : atanI q11EdgeS002G029082P00AtanArgument = q11EdgeS002G029082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G029082P00AtanArgument q11EdgeS002G029082P00AtanMagnitude q11EdgeS002G029082P00AtanPositive q11EdgeS002G029082P00AtanValue
    q11EdgeS002G029082P00AtanMagnitude_exact q11EdgeS002G029082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P00AtanArgument = N3.frac (42061793746980829911) (3765237321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt7 : (0 : Int) * 3765237321875000000 ≤ (42061793746980829911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42061793746980829911 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G029082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082P00AtanPositive.lo = N3.frac (4368991512682072635778259470295349749710484443789224672790546717989524245573463308630771974141727780514624236003912757437021175811449990035799408972292833362812946928606936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e2ea78dfedd5522
  have hBridge10 : q11EdgeS002G029082P00AtanPositive.hi = N3.frac (4368991512684765486255909180810322507691124023659778286625816082541284436106723477684546454510407107181291284296726760316500917722003814572070161965596337207589739316777812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83a31a3e292ca476
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1628945704140 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4368991512682072635778259470295349749710484443789224672790546717989524245573463308630771974141727780514624236003912757437021175811449990035799408972292833362812946928606936807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2580936027652194691315956150850533440494811160422515438378360451462953595875552078946950127771181496964843838134546842135242301559080609551134946197712287680112748749737951232 rfl
  have hInt13 : (4368991512682072635778259470295349749710484443789224672790546717989524245573463308630771974141727780514624236003912757437021175811449990035799408972292833362812946928606936807 : Int) * 1099511627776 < ((1628945704140 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 368061571001439519378926447021450635737161658857681630467136742054853341305419227547387898405225558212389975595972025836961524863107541050608724307556550719887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G029082P00AtanPositive.lo) = N3.frac (1628945704140) 1099511627776 := root129_rdn_cert (1628945704140 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1628945704142 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4368991512684765486255909180810322507691124023659778286625816082541284436106723477684546454510407107181291284296726760316500917722003814572070161965596337207589739316777812249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2592758841036572795673953900567668521308005659438651707263862957165940603115101359427775172221504870840736214027150150252442284674236435277751215667248883385878453218101428223 rfl
  have hInt17 : (4368991512684765486255909180810322507691124023659778286625816082541284436106723477684546454510407107181291284296726760316500917722003814572070161965596337207589739316777812249 : Int) * 1099511627776 ≤ (1628945704142 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 356238757617061415020928697304315554923967159841545361581634236351866334065869947066562853954902184336497599703368717719761541747951715323992454838019955014121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G029082P00AtanPositive.hi) = N3.frac (1628945704142) 1099511627776 := root129_rup_cert (1628945704142 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G029082P00AtanValue.lo = N3.frac (407236426035) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G029082P00AtanValue.hi = N3.frac (814472852071) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1628945704140 : Int) * 274877906944 = (407236426035 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G029082P00AtanPositive.lo) = q11EdgeS002G029082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1628945704142 : Int) * 549755813888 = (814472852071 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G029082P00AtanPositive.hi) = q11EdgeS002G029082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G029082P00 : EV := ⟨⟨((-121470843229 : Rat) / 549755813888), ((-121470843227 : Rat) / 549755813888)⟩, ⟨((420042506179 : Rat) / 549755813888), ((840085012359 : Rat) / 1099511627776)⟩, ⟨((407236426035 : Rat) / 274877906944), ((814472852071 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G029082P00AtU_exact : edge q11EdgeS002G029082P00U q11EdgeS002G029082Y = q11EdgeS002G029082P00 := by
  refine q11Edge082_exact q11EdgeS002G029082P00U q11EdgeS002G029082Y q11EdgeS002G029082P00LogArgument q11EdgeS002G029082P00AtanArgument q11EdgeS002G029082P00LogValue q11EdgeS002G029082P00AtanValue q11EdgeS002G029082P00
    q11EdgeS002G029082P00LogArgument_exact q11EdgeS002G029082P00AtanArgument_exact q11EdgeS002G029082P00LogValue_exact q11EdgeS002G029082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P00U = N3.frac (42061793746980829911) (19669665174960445000) := rfl
  have hBridge5 : q11EdgeS002G029082Y = N3.frac (753047464375000) (3933933034992089) := rfl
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
  have hInt17 : 0 < (19669665174960445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19669665174960444999 rfl
  have hInt18 : (0 : Int) * 19669665174960445000 ≤ (42061793746980829911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42061793746980829911 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G029082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3933933034992089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3933933034992088 rfl
  have hInt22 : (0 : Int) * 3933933034992089 ≤ (753047464375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 753047464375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G029082P00LogValue.lo = N3.frac (420042506179) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G029082P00LogValue.hi = N3.frac (840085012359) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (420042506179 : Int) * (549755813888 : Int) = (420042506179 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P00LogValue.lo) = N3.frac (420042506179) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (840085012359 : Int) * (1099511627776 : Int) = (840085012359 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P00LogValue.hi) = N3.frac (840085012359) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G029082P00AtanValue.lo = N3.frac (407236426035) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G029082P00AtanValue.hi = N3.frac (814472852071) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((420042506179 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-129713307709 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P00LogValue.lo) - (1 : Rat)) = N3.frac (-129713307709) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10813512787164829359181660160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (42061793746980829911 : Int) * (-129713307709 : Int) * (10813512787164829359181660160000 : Int) = (-5455974395094616479969734083899 : Int) * 19669665174960445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P00LogValue.lo) - (1 : Rat))) = N3.frac (-5455974395094616479969734083899) (10813512787164829359181660160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (135168909839560366989770752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (753047464375000 : Int) * (407236426035 : Int) * (135168909839560366989770752 : Int) = (38333544753349248125390625 : Int) * 3933933034992089 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G029082Y * q11EdgeS002G029082P00AtanValue.lo) = N3.frac (38333544753349248125390625) (135168909839560366989770752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10813512787164829359181660160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (135168909839560366989770752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10813512787164829359181660160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5455974395094616479969734083899 : Int) * 135168909839560366989770752 + (38333544753349248125390625 : Int) * 10813512787164829359181660160000) * (10813512787164829359181660160000 : Int) = (-2389290814826676629938484083899 : Int) * 10813512787164829359181660160000 * 135168909839560366989770752 := rfl
  have hBridge57 : ((q11EdgeS002G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P00AtanValue.lo)) = N3.frac (-2389290814826676629938484083899) (10813512787164829359181660160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((840085012359 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-259426615417 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P00LogValue.hi) - (1 : Rat)) = N3.frac (-259426615417) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21627025574329658718363320320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (42061793746980829911 : Int) * (-259426615417 : Int) * (21627025574329658718363320320000 : Int) = (-10911948790147171166192487337887 : Int) * 19669665174960445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P00LogValue.hi) - (1 : Rat))) = N3.frac (-10911948790147171166192487337887) (21627025574329658718363320320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (270337819679120733979541504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (753047464375000 : Int) * (814472852071 : Int) * (270337819679120733979541504 : Int) = (76667089506792627183828125 : Int) * 3933933034992089 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G029082Y * q11EdgeS002G029082P00AtanValue.hi) = N3.frac (76667089506792627183828125) (270337819679120733979541504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21627025574329658718363320320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (270337819679120733979541504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21627025574329658718363320320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10911948790147171166192487337887 : Int) * 270337819679120733979541504 + (76667089506792627183828125 : Int) * 21627025574329658718363320320000) * (21627025574329658718363320320000 : Int) = (-4778581629603760991486237337887 : Int) * 21627025574329658718363320320000 * 270337819679120733979541504 := rfl
  have hBridge77 : ((q11EdgeS002G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P00AtanValue.hi)) = N3.frac (-4778581629603760991486237337887) (21627025574329658718363320320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10813512787164829359181660160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-242941686458 : Int) * 10813512787164829359181660160000 ≤ (-2389290814826676629938484083899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8647044251343336220972470501376 rfl
  have hInt80 : (-2389290814826676629938484083899 : Int) * 1099511627776 < ((-242941686458 : Int)+1) * 10813512787164829359181660160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2166468535821493138209189658623 rfl
  have hBridge81 : (rdn ((q11EdgeS002G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P00AtanValue.lo))) = N3.frac (-242941686458) 1099511627776 := root129_rdn_cert (-242941686458 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21627025574329658718363320320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-242941686454 : Int)-1) * 21627025574329658718363320320000 < (-4778581629603760991486237337887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6940287523094423072565979250687 rfl
  have hInt84 : (-4778581629603760991486237337887 : Int) * 1099511627776 ≤ (-242941686454 : Int) * 21627025574329658718363320320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14686738051235235645797341069312 rfl
  have hBridge85 : (rup ((q11EdgeS002G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P00AtanValue.hi))) = N3.frac (-242941686454) 1099511627776 := root129_rup_cert (-242941686454 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G029082P00.g.lo = N3.frac (-121470843229) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-242941686458 : Int) * 549755813888 = (-121470843229 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P00AtanValue.lo))) = q11EdgeS002G029082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G029082P00.g.hi = N3.frac (-121470843227) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-242941686454 : Int) * 549755813888 = (-121470843227 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P00AtanValue.hi))) = q11EdgeS002G029082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G029082P00.l.lo = N3.frac (420042506179) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (420042506179 : Int) * 549755813888 = (420042506179 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P00LogValue.lo) = q11EdgeS002G029082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G029082P00.l.hi = N3.frac (840085012359) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (840085012359 : Int) * 1099511627776 = (840085012359 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P00LogValue.hi) = q11EdgeS002G029082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G029082P00.a.lo = N3.frac (407236426035) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (407236426035 : Int) * 274877906944 = (407236426035 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G029082P00AtanValue.lo = q11EdgeS002G029082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G029082P00.a.hi = N3.frac (814472852071) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (814472852071 : Int) * 549755813888 = (814472852071 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G029082P00AtanValue.hi = q11EdgeS002G029082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G029082P00_exact : edge (q11EdgeS002G029082X - pinnedEdge 0) q11EdgeS002G029082Y = q11EdgeS002G029082P00 := by
  rw [q11EdgeS002G029082P00U_exact]
  exact q11EdgeS002G029082P00AtU_exact

end Li2Lean.P0.Q11Data
end
