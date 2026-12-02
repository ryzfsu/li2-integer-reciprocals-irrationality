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
def q11EdgeS002G029082P02U : Rat := ((37144377453240718661 : Rat) / 19669665174960445000)
def q11EdgeS002G029082P02LogArgument : Rat := ((1393881788478857879170903071339753632921 : Rat) / 386895728095051713413007314598025000000)
def q11EdgeS002G029082P02AtanArgument : Rat := ((37144377453240718661 : Rat) / 3765237321875000000)
theorem q11EdgeS002G029082P02U_exact : q11EdgeS002G029082X - pinnedEdge 2 = q11EdgeS002G029082P02U := by
  have hBridge1 : q11EdgeS002G029082X = N3.frac (46979210040720941161) (19669665174960445000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46979210040720941161 : Int) * 32 - (16 : Int) * 19669665174960445000) * (19669665174960445000 : Int) = (37144377453240718661 : Int) * 19669665174960445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G029082X - pinnedEdge 2) = N3.frac (37144377453240718661) (19669665174960445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G029082P02U = N3.frac (37144377453240718661) (19669665174960445000) := rfl
  have hInt9 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (37144377453240718661 : Int) * 19669665174960445000 = (37144377453240718661 : Int) * 19669665174960445000 := rfl
  have hBridge12 : (q11EdgeS002G029082X - pinnedEdge 2) = q11EdgeS002G029082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G029082P02LogArgument_exact : q11EdgeS002G029082P02U ^ 2 + q11EdgeS002G029082Y ^ 2 = q11EdgeS002G029082P02LogArgument := by
  have hBridge1 : q11EdgeS002G029082P02U = N3.frac (37144377453240718661) (19669665174960445000) := rfl
  have hInt2 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37144377453240718661 : Int) * (37144377453240718661 : Int) * (386895728095051713413007314598025000000 : Int) = (1379704776388817456817387446339753632921 : Int) * 19669665174960445000 * 19669665174960445000 := rfl
  have hBridge6 : (q11EdgeS002G029082P02U * q11EdgeS002G029082P02U) = N3.frac (1379704776388817456817387446339753632921) (386895728095051713413007314598025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P02U ^ 2) = (q11EdgeS002G029082P02U * q11EdgeS002G029082P02U) := pow_two q11EdgeS002G029082P02U
  have hBridge8 : (q11EdgeS002G029082P02U ^ 2) = N3.frac (1379704776388817456817387446339753632921) (386895728095051713413007314598025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1379704776388817456817387446339753632921 : Int) * 15475829123802068536520292583921 + (567080483601616894140625000000 : Int) * 386895728095051713413007314598025000000) * (386895728095051713413007314598025000000 : Int) = (1393881788478857879170903071339753632921 : Int) * 386895728095051713413007314598025000000 * 15475829123802068536520292583921 := rfl
  have hBridge21 : ((q11EdgeS002G029082P02U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = N3.frac (1393881788478857879170903071339753632921) (386895728095051713413007314598025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G029082P02LogArgument = N3.frac (1393881788478857879170903071339753632921) (386895728095051713413007314598025000000) := rfl
  have hInt23 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1393881788478857879170903071339753632921 : Int) * 386895728095051713413007314598025000000 = (1393881788478857879170903071339753632921 : Int) * 386895728095051713413007314598025000000 := rfl
  have hBridge26 : ((q11EdgeS002G029082P02U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = q11EdgeS002G029082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G029082P02AtanArgument_exact : q11EdgeS002G029082P02U / q11EdgeS002G029082Y = q11EdgeS002G029082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G029082P02U = N3.frac (37144377453240718661) (19669665174960445000) := rfl
  have hBridge2 : q11EdgeS002G029082Y = N3.frac (753047464375000) (3933933034992089) := rfl
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (753047464375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (37144377453240718661 : Int) * 3933933034992089 * (3765237321875000000 : Int) = (37144377453240718661 : Int) * 19669665174960445000 * (753047464375000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G029082P02U / q11EdgeS002G029082Y) = N3.frac (37144377453240718661) (3765237321875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G029082P02AtanArgument = N3.frac (37144377453240718661) (3765237321875000000) := rfl
  have hInt10 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (37144377453240718661 : Int) * 3765237321875000000 = (37144377453240718661 : Int) * 3765237321875000000 := rfl
  have hBridge13 : (q11EdgeS002G029082P02U / q11EdgeS002G029082Y) = q11EdgeS002G029082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G029082P02LogK : Int := 2
def q11EdgeS002G029082P02LogDown : Rat := ((495155775473 : Rat) / 549755813888)
def q11EdgeS002G029082P02LogUp : Rat := ((990311550947 : Rat) / 1099511627776)
def q11EdgeS002G029082P02LogY : Rat := ((-54600038415 : Rat) / 1044911589361)
theorem q11EdgeS002G029082P02LogK_exact : logRed q11EdgeS002G029082P02LogArgument = q11EdgeS002G029082P02LogK := by
  have hBridge1 : q11EdgeS002G029082P02LogArgument = N3.frac (1393881788478857879170903071339753632921) (386895728095051713413007314598025000000) := rfl
  have hInt2 : (386895728095051713413007314598025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (142556630947021231746412127840433765481 : Int) * 1393881788478857879170903071339753632921 + (-513593398103213280376080582000838804939 : Int) * 386895728095051713413007314598025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G029082P02LogArgument.num = (1393881788478857879170903071339753632921 : Int) ∧ q11EdgeS002G029082P02LogArgument.den = (386895728095051713413007314598025000000 : Nat) := N3.canonical hInt2 (142556630947021231746412127840433765481) (-513593398103213280376080582000838804939) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 1393881788478857879170903071339753632921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1393881788478857879170903071339753632921 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1393881788478857879170903071339753632921 = 130 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1393881788478857879170903071339753632921 : Int) * 1 * (1547582912380206853652029258392100000000 : Int) = (1393881788478857879170903071339753632921 : Int) * 386895728095051713413007314598025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G029082P02LogArgument / pow2z (2 : Int)) = N3.frac (1393881788478857879170903071339753632921) (1547582912380206853652029258392100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (1393881788478857879170903071339753632921 : Int) * 3 ≤ (4 : Int) * 1547582912380206853652029258392100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2008686284084253777095407819549139101237 rfl
  have hBridge42 : (q11EdgeS002G029082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1547582912380206853652029258392100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1547582912380206853652029258392099999999 rfl
  have hInt45 : (2 : Int) * 1547582912380206853652029258392100000000 ≤ (1393881788478857879170903071339753632921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1086479540676159930208650697235060898763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G029082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 128 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G029082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G029082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1393881788478857879170903071339753632921 : Int) - (Nat.log2 386895728095051713413007314598025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G029082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G029082P02LogDown_exact : rdn (q11EdgeS002G029082P02LogArgument / pow2z q11EdgeS002G029082P02LogK) = q11EdgeS002G029082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G029082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G029082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G029082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P02LogArgument = N3.frac (1393881788478857879170903071339753632921) (386895728095051713413007314598025000000) := rfl
  have hInt10 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1547582912380206853652029258392100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1393881788478857879170903071339753632921 : Int) * 1 * (1547582912380206853652029258392100000000 : Int) = (1393881788478857879170903071339753632921 : Int) * 386895728095051713413007314598025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P02LogArgument / pow2z q11EdgeS002G029082P02LogK) = N3.frac (1393881788478857879170903071339753632921) (1547582912380206853652029258392100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1547582912380206853652029258392100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (990311550946 : Int) * 1547582912380206853652029258392100000000 ≤ (1393881788478857879170903071339753632921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 940876016122822186239632877851691613696 rfl
  have hInt18 : (1393881788478857879170903071339753632921 : Int) * 1099511627776 < ((990311550946 : Int)+1) * 1547582912380206853652029258392100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 606706896257384667412396380540408386303 rfl
  have hBridge19 : (rdn (q11EdgeS002G029082P02LogArgument / pow2z q11EdgeS002G029082P02LogK)) = N3.frac (990311550946) 1099511627776 := root129_rdn_cert (990311550946 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G029082P02LogDown = N3.frac (495155775473) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (990311550946 : Int) * 549755813888 = (495155775473 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G029082P02LogArgument / pow2z q11EdgeS002G029082P02LogK)) = q11EdgeS002G029082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G029082P02LogUp_exact : rup (q11EdgeS002G029082P02LogArgument / pow2z q11EdgeS002G029082P02LogK) = q11EdgeS002G029082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G029082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G029082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G029082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P02LogArgument = N3.frac (1393881788478857879170903071339753632921) (386895728095051713413007314598025000000) := rfl
  have hInt10 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1547582912380206853652029258392100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1393881788478857879170903071339753632921 : Int) * 1 * (1547582912380206853652029258392100000000 : Int) = (1393881788478857879170903071339753632921 : Int) * 386895728095051713413007314598025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P02LogArgument / pow2z q11EdgeS002G029082P02LogK) = N3.frac (1393881788478857879170903071339753632921) (1547582912380206853652029258392100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1547582912380206853652029258392100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((990311550947 : Int)-1) * 1547582912380206853652029258392100000000 < (1393881788478857879170903071339753632921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 940876016122822186239632877851691613695 rfl
  have hInt18 : (1393881788478857879170903071339753632921 : Int) * 1099511627776 ≤ (990311550947 : Int) * 1547582912380206853652029258392100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 606706896257384667412396380540408386304 rfl
  have hBridge19 : (rup (q11EdgeS002G029082P02LogArgument / pow2z q11EdgeS002G029082P02LogK)) = N3.frac (990311550947) 1099511627776 := root129_rup_cert (990311550947 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G029082P02LogUp = N3.frac (990311550947) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (990311550947 : Int) * 1099511627776 = (990311550947 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G029082P02LogArgument / pow2z q11EdgeS002G029082P02LogK)) = q11EdgeS002G029082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G029082P02LogY_exact : logCoordinate q11EdgeS002G029082P02LogDown = q11EdgeS002G029082P02LogY := by
  have hBridge1 : q11EdgeS002G029082P02LogDown = N3.frac (495155775473) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((495155775473 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-54600038415 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G029082P02LogDown - (1 : Rat)) = N3.frac (-54600038415) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((495155775473 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1044911589361 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G029082P02LogDown + (1 : Rat)) = N3.frac (1044911589361) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-54600038415 : Int) * 549755813888 * (1044911589361 : Int) = (-54600038415 : Int) * 549755813888 * (1044911589361 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G029082P02LogDown - (1 : Rat)) / (q11EdgeS002G029082P02LogDown + (1 : Rat))) = N3.frac (-54600038415) (1044911589361) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G029082P02LogDown = ((q11EdgeS002G029082P02LogDown - (1 : Rat)) / (q11EdgeS002G029082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G029082P02LogDown = N3.frac (-54600038415) (1044911589361) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G029082P02LogY = N3.frac (-54600038415) (1044911589361) := rfl
  have hInt23 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-54600038415 : Int) * 1044911589361 = (-54600038415 : Int) * 1044911589361 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G029082P02LogDown = q11EdgeS002G029082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G029082P02LogH0 : Rat := ((119586435376947270342002268432646316315934464926225236764725994178061192430197587193174339121681562105021132339451291681052 : Rat) / 119477516282719097011760464414689392617314508129639090301950577671643604305190627248510646499837953346183483767653002111277)
def q11EdgeS002G029082P02LogH1 : Rat := ((109607274648401591463308650654691814114866536411008286717306111416750878563858672229906511394920557 : Rat) / 328282965893032239939288876375072514851997229801839282828111289318115400270547569444345281838846311)
def q11EdgeS002G029082P02LogH2 : Rat := ((100419019204134473049739055122297951383677019001948671356304299381598642272 : Rat) / 501115695927772395645709190339719614014581437613791234830487276882488061985)
def q11EdgeS002G029082P02LogH3 : Rat := ((13141176115949214922966046900529059443275194917751 : Rat) / 91792861693713203600171072369203406417191268326157)
def q11EdgeS002G029082P02LogH4 : Rat := ((12037073003144517253681556 : Rat) / 108092182728512177750443779)
def q11EdgeS002G029082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082P02LogP1 : Rat := ((2981164194919475712225 : Rat) / 1091840229580931088388321)
def q11EdgeS002G029082P02LogP2 : Rat := ((8887339957069885777921071728671671014450625 : Rat) / 1192115086931340306495728212587057226197289199041)
def q11EdgeS002G029082P02LogP3 : Rat := ((26494619668093933873620668945375044417983556490114126688971390625 : Rat) / 1301599210202006222456387507375895101336575162633223986572694225668800161)
def q11EdgeS002G029082P02LogP4 : Rat := ((78984811512530959182092822354929242038081806875070990660827492230513131697570562890625 : Rat) / 1421138380489317056014237560065248982043278051090213345576239347697469265240465668590239315319681)
def q11EdgeS002G029082P02LogP5 : Rat := ((235466692023620893650572431195235017068348033661229348515438118983719624290115514522795304897301576650390625 : Rat) / 1551656055619728532620265771619342761263824780904403770155202307423942913054423730500138266231661731768616672307181845601)
def q11EdgeS002G029082P02LogP6 : Rat := ((701964871356949914735052027195514322751326534026342999571008306132281823729294934743107732494517851498223385034514599746337890625 : Rat) / 1694160503998486379169442992019767990359405315045451824923606061812228812014609044324073966046711496868720104070743147686110097214834105353625921)
theorem q11EdgeS002G029082P02LogH6_exact : hsum (q11EdgeS002G029082P02LogY ^ 2) 6 0 = q11EdgeS002G029082P02LogH6 := by
  have hBridge1 : q11EdgeS002G029082P02LogY = N3.frac (-54600038415) (1044911589361) := rfl
  have hInt2 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54600038415 : Int) * (-54600038415 : Int) * (1091840229580931088388321 : Int) = (2981164194919475712225 : Int) * 1044911589361 * 1044911589361 := rfl
  have hBridge6 : (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogY) = N3.frac (2981164194919475712225) (1091840229580931088388321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P02LogY ^ 2) = (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogY) := pow_two q11EdgeS002G029082P02LogY
  have hBridge8 : (q11EdgeS002G029082P02LogY ^ 2) = N3.frac (2981164194919475712225) (1091840229580931088388321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G029082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G029082P02LogH5_exact : hsum (q11EdgeS002G029082P02LogY ^ 2) 5 1 = q11EdgeS002G029082P02LogH5 := by
  have hBridge1 : q11EdgeS002G029082P02LogY = N3.frac (-54600038415) (1044911589361) := rfl
  have hInt2 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54600038415 : Int) * (-54600038415 : Int) * (1091840229580931088388321 : Int) = (2981164194919475712225 : Int) * 1044911589361 * 1044911589361 := rfl
  have hBridge6 : (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogY) = N3.frac (2981164194919475712225) (1091840229580931088388321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P02LogY ^ 2) = (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogY) := pow_two q11EdgeS002G029082P02LogY
  have hBridge8 : (q11EdgeS002G029082P02LogY ^ 2) = N3.frac (2981164194919475712225) (1091840229580931088388321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2981164194919475712225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1091840229580931088388321 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G029082P02LogY ^ 2) * q11EdgeS002G029082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082P02LogY ^ 2) * q11EdgeS002G029082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082P02LogY ^ 2) * q11EdgeS002G029082P02LogH6)) = q11EdgeS002G029082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P02LogY ^ 2) 5 0 q11EdgeS002G029082P02LogH6 q11EdgeS002G029082P02LogH5 q11EdgeS002G029082P02LogH6_exact hBridge32
theorem q11EdgeS002G029082P02LogH4_exact : hsum (q11EdgeS002G029082P02LogY ^ 2) 4 2 = q11EdgeS002G029082P02LogH4 := by
  have hBridge1 : q11EdgeS002G029082P02LogY = N3.frac (-54600038415) (1044911589361) := rfl
  have hInt2 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54600038415 : Int) * (-54600038415 : Int) * (1091840229580931088388321 : Int) = (2981164194919475712225 : Int) * 1044911589361 * 1044911589361 := rfl
  have hBridge6 : (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogY) = N3.frac (2981164194919475712225) (1091840229580931088388321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P02LogY ^ 2) = (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogY) := pow_two q11EdgeS002G029082P02LogY
  have hBridge8 : (q11EdgeS002G029082P02LogY ^ 2) = N3.frac (2981164194919475712225) (1091840229580931088388321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P02LogH4 = N3.frac (12037073003144517253681556) (108092182728512177750443779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12010242525390241972271531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2981164194919475712225 : Int) * (1 : Int) * (12010242525390241972271531 : Int) = (2981164194919475712225 : Int) * 1091840229580931088388321 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G029082P02LogY ^ 2) * q11EdgeS002G029082P02LogH5) = N3.frac (2981164194919475712225) (12010242525390241972271531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12010242525390241972271531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108092182728512177750443779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12010242525390241972271531 + (2981164194919475712225 : Int) * 9) * (108092182728512177750443779 : Int) = (12037073003144517253681556 : Int) * 9 * 12010242525390241972271531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082P02LogY ^ 2) * q11EdgeS002G029082P02LogH5)) = N3.frac (12037073003144517253681556) (108092182728512177750443779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108092182728512177750443779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108092182728512177750443779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12037073003144517253681556 : Int) * 108092182728512177750443779 = (12037073003144517253681556 : Int) * 108092182728512177750443779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082P02LogY ^ 2) * q11EdgeS002G029082P02LogH5)) = q11EdgeS002G029082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P02LogY ^ 2) 4 1 q11EdgeS002G029082P02LogH5 q11EdgeS002G029082P02LogH4 q11EdgeS002G029082P02LogH5_exact hBridge32
theorem q11EdgeS002G029082P02LogH3_exact : hsum (q11EdgeS002G029082P02LogY ^ 2) 3 3 = q11EdgeS002G029082P02LogH3 := by
  have hBridge1 : q11EdgeS002G029082P02LogY = N3.frac (-54600038415) (1044911589361) := rfl
  have hInt2 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54600038415 : Int) * (-54600038415 : Int) * (1091840229580931088388321 : Int) = (2981164194919475712225 : Int) * 1044911589361 * 1044911589361 := rfl
  have hBridge6 : (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogY) = N3.frac (2981164194919475712225) (1091840229580931088388321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P02LogY ^ 2) = (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogY) := pow_two q11EdgeS002G029082P02LogY
  have hBridge8 : (q11EdgeS002G029082P02LogY ^ 2) = N3.frac (2981164194919475712225) (1091840229580931088388321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P02LogH3 = N3.frac (13141176115949214922966046900529059443275194917751) (91792861693713203600171072369203406417191268326157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P02LogH4 = N3.frac (12037073003144517253681556) (108092182728512177750443779) := rfl
  have hInt19 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108092182728512177750443779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13113265956244743371453010338457629488170181189451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2981164194919475712225 : Int) * (12037073003144517253681556 : Int) * (13113265956244743371453010338457629488170181189451 : Int) = (3987165672067364501862366010204279300716246900 : Int) * 1091840229580931088388321 * 108092182728512177750443779 := rfl
  have hBridge23 : ((q11EdgeS002G029082P02LogY ^ 2) * q11EdgeS002G029082P02LogH4) = N3.frac (3987165672067364501862366010204279300716246900) (13113265956244743371453010338457629488170181189451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13113265956244743371453010338457629488170181189451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91792861693713203600171072369203406417191268326157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13113265956244743371453010338457629488170181189451 + (3987165672067364501862366010204279300716246900 : Int) * 7) * (91792861693713203600171072369203406417191268326157 : Int) = (13141176115949214922966046900529059443275194917751 : Int) * 7 * 13113265956244743371453010338457629488170181189451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082P02LogY ^ 2) * q11EdgeS002G029082P02LogH4)) = N3.frac (13141176115949214922966046900529059443275194917751) (91792861693713203600171072369203406417191268326157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91792861693713203600171072369203406417191268326157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91792861693713203600171072369203406417191268326157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13141176115949214922966046900529059443275194917751 : Int) * 91792861693713203600171072369203406417191268326157 = (13141176115949214922966046900529059443275194917751 : Int) * 91792861693713203600171072369203406417191268326157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082P02LogY ^ 2) * q11EdgeS002G029082P02LogH4)) = q11EdgeS002G029082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P02LogY ^ 2) 3 2 q11EdgeS002G029082P02LogH4 q11EdgeS002G029082P02LogH3 q11EdgeS002G029082P02LogH4_exact hBridge32
theorem q11EdgeS002G029082P02LogH2_exact : hsum (q11EdgeS002G029082P02LogY ^ 2) 2 4 = q11EdgeS002G029082P02LogH2 := by
  have hBridge1 : q11EdgeS002G029082P02LogY = N3.frac (-54600038415) (1044911589361) := rfl
  have hInt2 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54600038415 : Int) * (-54600038415 : Int) * (1091840229580931088388321 : Int) = (2981164194919475712225 : Int) * 1044911589361 * 1044911589361 := rfl
  have hBridge6 : (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogY) = N3.frac (2981164194919475712225) (1091840229580931088388321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P02LogY ^ 2) = (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogY) := pow_two q11EdgeS002G029082P02LogY
  have hBridge8 : (q11EdgeS002G029082P02LogY ^ 2) = N3.frac (2981164194919475712225) (1091840229580931088388321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P02LogH2 = N3.frac (100419019204134473049739055122297951383677019001948671356304299381598642272) (501115695927772395645709190339719614014581437613791234830487276882488061985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P02LogH3 = N3.frac (13141176115949214922966046900529059443275194917751) (91792861693713203600171072369203406417191268326157) := rfl
  have hInt19 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91792861693713203600171072369203406417191268326157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100223139185554479129141838067943922802916287522758246966097455376497612397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2981164194919475712225 : Int) * (13141176115949214922966046900529059443275194917751 : Int) * (100223139185554479129141838067943922802916287522758246966097455376497612397 : Int) = (39176003715998784119443410870805716152146295838084878041368801020205975 : Int) * 1091840229580931088388321 * 91792861693713203600171072369203406417191268326157 := rfl
  have hBridge23 : ((q11EdgeS002G029082P02LogY ^ 2) * q11EdgeS002G029082P02LogH3) = N3.frac (39176003715998784119443410870805716152146295838084878041368801020205975) (100223139185554479129141838067943922802916287522758246966097455376497612397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100223139185554479129141838067943922802916287522758246966097455376497612397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (501115695927772395645709190339719614014581437613791234830487276882488061985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 100223139185554479129141838067943922802916287522758246966097455376497612397 + (39176003715998784119443410870805716152146295838084878041368801020205975 : Int) * 5) * (501115695927772395645709190339719614014581437613791234830487276882488061985 : Int) = (100419019204134473049739055122297951383677019001948671356304299381598642272 : Int) * 5 * 100223139185554479129141838067943922802916287522758246966097455376497612397 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082P02LogY ^ 2) * q11EdgeS002G029082P02LogH3)) = N3.frac (100419019204134473049739055122297951383677019001948671356304299381598642272) (501115695927772395645709190339719614014581437613791234830487276882488061985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (501115695927772395645709190339719614014581437613791234830487276882488061985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (501115695927772395645709190339719614014581437613791234830487276882488061985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100419019204134473049739055122297951383677019001948671356304299381598642272 : Int) * 501115695927772395645709190339719614014581437613791234830487276882488061985 = (100419019204134473049739055122297951383677019001948671356304299381598642272 : Int) * 501115695927772395645709190339719614014581437613791234830487276882488061985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082P02LogY ^ 2) * q11EdgeS002G029082P02LogH3)) = q11EdgeS002G029082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P02LogY ^ 2) 2 3 q11EdgeS002G029082P02LogH3 q11EdgeS002G029082P02LogH2 q11EdgeS002G029082P02LogH3_exact hBridge32
theorem q11EdgeS002G029082P02LogH1_exact : hsum (q11EdgeS002G029082P02LogY ^ 2) 1 5 = q11EdgeS002G029082P02LogH1 := by
  have hBridge1 : q11EdgeS002G029082P02LogY = N3.frac (-54600038415) (1044911589361) := rfl
  have hInt2 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54600038415 : Int) * (-54600038415 : Int) * (1091840229580931088388321 : Int) = (2981164194919475712225 : Int) * 1044911589361 * 1044911589361 := rfl
  have hBridge6 : (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogY) = N3.frac (2981164194919475712225) (1091840229580931088388321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P02LogY ^ 2) = (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogY) := pow_two q11EdgeS002G029082P02LogY
  have hBridge8 : (q11EdgeS002G029082P02LogY ^ 2) = N3.frac (2981164194919475712225) (1091840229580931088388321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P02LogH1 = N3.frac (109607274648401591463308650654691814114866536411008286717306111416750878563858672229906511394920557) (328282965893032239939288876375072514851997229801839282828111289318115400270547569444345281838846311) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P02LogH2 = N3.frac (100419019204134473049739055122297951383677019001948671356304299381598642272) (501115695927772395645709190339719614014581437613791234830487276882488061985) := rfl
  have hInt19 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (501115695927772395645709190339719614014581437613791234830487276882488061985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (109427655297677413313096292125024171617332409933946427609370429772705133423515856481448427279615437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2981164194919475712225 : Int) * (100419019204134473049739055122297951383677019001948671356304299381598642272 : Int) * (109427655297677413313096292125024171617332409933946427609370429772705133423515856481448427279615437 : Int) = (59873116908059383404119509889214165844708825687286369311893881348581713447605249486028038435040 : Int) * 1091840229580931088388321 * 501115695927772395645709190339719614014581437613791234830487276882488061985 := rfl
  have hBridge23 : ((q11EdgeS002G029082P02LogY ^ 2) * q11EdgeS002G029082P02LogH2) = N3.frac (59873116908059383404119509889214165844708825687286369311893881348581713447605249486028038435040) (109427655297677413313096292125024171617332409933946427609370429772705133423515856481448427279615437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (109427655297677413313096292125024171617332409933946427609370429772705133423515856481448427279615437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (328282965893032239939288876375072514851997229801839282828111289318115400270547569444345281838846311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 109427655297677413313096292125024171617332409933946427609370429772705133423515856481448427279615437 + (59873116908059383404119509889214165844708825687286369311893881348581713447605249486028038435040 : Int) * 3) * (328282965893032239939288876375072514851997229801839282828111289318115400270547569444345281838846311 : Int) = (109607274648401591463308650654691814114866536411008286717306111416750878563858672229906511394920557 : Int) * 3 * 109427655297677413313096292125024171617332409933946427609370429772705133423515856481448427279615437 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082P02LogY ^ 2) * q11EdgeS002G029082P02LogH2)) = N3.frac (109607274648401591463308650654691814114866536411008286717306111416750878563858672229906511394920557) (328282965893032239939288876375072514851997229801839282828111289318115400270547569444345281838846311) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (328282965893032239939288876375072514851997229801839282828111289318115400270547569444345281838846311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (328282965893032239939288876375072514851997229801839282828111289318115400270547569444345281838846311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (109607274648401591463308650654691814114866536411008286717306111416750878563858672229906511394920557 : Int) * 328282965893032239939288876375072514851997229801839282828111289318115400270547569444345281838846311 = (109607274648401591463308650654691814114866536411008286717306111416750878563858672229906511394920557 : Int) * 328282965893032239939288876375072514851997229801839282828111289318115400270547569444345281838846311 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082P02LogY ^ 2) * q11EdgeS002G029082P02LogH2)) = q11EdgeS002G029082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P02LogY ^ 2) 1 4 q11EdgeS002G029082P02LogH2 q11EdgeS002G029082P02LogH1 q11EdgeS002G029082P02LogH2_exact hBridge32
theorem q11EdgeS002G029082P02LogH0_exact : hsum (q11EdgeS002G029082P02LogY ^ 2) 0 6 = q11EdgeS002G029082P02LogH0 := by
  have hBridge1 : q11EdgeS002G029082P02LogY = N3.frac (-54600038415) (1044911589361) := rfl
  have hInt2 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54600038415 : Int) * (-54600038415 : Int) * (1091840229580931088388321 : Int) = (2981164194919475712225 : Int) * 1044911589361 * 1044911589361 := rfl
  have hBridge6 : (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogY) = N3.frac (2981164194919475712225) (1091840229580931088388321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P02LogY ^ 2) = (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogY) := pow_two q11EdgeS002G029082P02LogY
  have hBridge8 : (q11EdgeS002G029082P02LogY ^ 2) = N3.frac (2981164194919475712225) (1091840229580931088388321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P02LogH0 = N3.frac (119586435376947270342002268432646316315934464926225236764725994178061192430197587193174339121681562105021132339451291681052) (119477516282719097011760464414689392617314508129639090301950577671643604305190627248510646499837953346183483767653002111277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P02LogH1 = N3.frac (109607274648401591463308650654691814114866536411008286717306111416750878563858672229906511394920557) (328282965893032239939288876375072514851997229801839282828111289318115400270547569444345281838846311) := rfl
  have hInt19 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (328282965893032239939288876375072514851997229801839282828111289318115400270547569444345281838846311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119477516282719097011760464414689392617314508129639090301950577671643604305190627248510646499837953346183483767653002111277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2981164194919475712225 : Int) * (109607274648401591463308650654691814114866536411008286717306111416750878563858672229906511394920557 : Int) * (119477516282719097011760464414689392617314508129639090301950577671643604305190627248510646499837953346183483767653002111277 : Int) = (108919094228173330241804017956923698619956796586146462775416506417588125006959944663692621843608758837648571798289569775 : Int) * 1091840229580931088388321 * 328282965893032239939288876375072514851997229801839282828111289318115400270547569444345281838846311 := rfl
  have hBridge23 : ((q11EdgeS002G029082P02LogY ^ 2) * q11EdgeS002G029082P02LogH1) = N3.frac (108919094228173330241804017956923698619956796586146462775416506417588125006959944663692621843608758837648571798289569775) (119477516282719097011760464414689392617314508129639090301950577671643604305190627248510646499837953346183483767653002111277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119477516282719097011760464414689392617314508129639090301950577671643604305190627248510646499837953346183483767653002111277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (119477516282719097011760464414689392617314508129639090301950577671643604305190627248510646499837953346183483767653002111277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 119477516282719097011760464414689392617314508129639090301950577671643604305190627248510646499837953346183483767653002111277 + (108919094228173330241804017956923698619956796586146462775416506417588125006959944663692621843608758837648571798289569775 : Int) * 1) * (119477516282719097011760464414689392617314508129639090301950577671643604305190627248510646499837953346183483767653002111277 : Int) = (119586435376947270342002268432646316315934464926225236764725994178061192430197587193174339121681562105021132339451291681052 : Int) * 1 * 119477516282719097011760464414689392617314508129639090301950577671643604305190627248510646499837953346183483767653002111277 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082P02LogY ^ 2) * q11EdgeS002G029082P02LogH1)) = N3.frac (119586435376947270342002268432646316315934464926225236764725994178061192430197587193174339121681562105021132339451291681052) (119477516282719097011760464414689392617314508129639090301950577671643604305190627248510646499837953346183483767653002111277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119477516282719097011760464414689392617314508129639090301950577671643604305190627248510646499837953346183483767653002111277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119477516282719097011760464414689392617314508129639090301950577671643604305190627248510646499837953346183483767653002111277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119586435376947270342002268432646316315934464926225236764725994178061192430197587193174339121681562105021132339451291681052 : Int) * 119477516282719097011760464414689392617314508129639090301950577671643604305190627248510646499837953346183483767653002111277 = (119586435376947270342002268432646316315934464926225236764725994178061192430197587193174339121681562105021132339451291681052 : Int) * 119477516282719097011760464414689392617314508129639090301950577671643604305190627248510646499837953346183483767653002111277 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082P02LogY ^ 2) * q11EdgeS002G029082P02LogH1)) = q11EdgeS002G029082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P02LogY ^ 2) 0 5 q11EdgeS002G029082P02LogH1 q11EdgeS002G029082P02LogH0 q11EdgeS002G029082P02LogH1_exact hBridge32
theorem q11EdgeS002G029082P02LogP0_exact : (q11EdgeS002G029082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G029082P02LogP0 := by
  have hBridge1 : q11EdgeS002G029082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G029082P02LogP1_exact : (q11EdgeS002G029082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G029082P02LogP1 := by
  have hBridge1 : q11EdgeS002G029082P02LogP1 = N3.frac (2981164194919475712225) (1091840229580931088388321) := rfl
  have hBridge2 : q11EdgeS002G029082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082P02LogY = N3.frac (-54600038415) (1044911589361) := rfl
  have hInt4 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54600038415 : Int) * (-54600038415 : Int) * (1091840229580931088388321 : Int) = (2981164194919475712225 : Int) * 1044911589361 * 1044911589361 := rfl
  have hBridge8 : (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogY) = N3.frac (2981164194919475712225) (1091840229580931088388321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P02LogY ^ 2) = (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogY) := pow_two q11EdgeS002G029082P02LogY
  have hBridge10 : (q11EdgeS002G029082P02LogY ^ 2) = N3.frac (2981164194919475712225) (1091840229580931088388321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2981164194919475712225 : Int) * (1091840229580931088388321 : Int) = (2981164194919475712225 : Int) * 1 * 1091840229580931088388321 := rfl
  have hBridge15 : (q11EdgeS002G029082P02LogP0 * (q11EdgeS002G029082P02LogY ^ 2)) = N3.frac (2981164194919475712225) (1091840229580931088388321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2981164194919475712225 : Int) * 1091840229580931088388321 = (2981164194919475712225 : Int) * 1091840229580931088388321 := rfl
  have hBridge19 : (q11EdgeS002G029082P02LogP0 * (q11EdgeS002G029082P02LogY ^ 2)) = q11EdgeS002G029082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P02LogY ^ 2) 0 q11EdgeS002G029082P02LogP0 q11EdgeS002G029082P02LogP1 q11EdgeS002G029082P02LogP0_exact hBridge19
theorem q11EdgeS002G029082P02LogP2_exact : (q11EdgeS002G029082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G029082P02LogP2 := by
  have hBridge1 : q11EdgeS002G029082P02LogP2 = N3.frac (8887339957069885777921071728671671014450625) (1192115086931340306495728212587057226197289199041) := rfl
  have hBridge2 : q11EdgeS002G029082P02LogP1 = N3.frac (2981164194919475712225) (1091840229580931088388321) := rfl
  have hBridge3 : q11EdgeS002G029082P02LogY = N3.frac (-54600038415) (1044911589361) := rfl
  have hInt4 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54600038415 : Int) * (-54600038415 : Int) * (1091840229580931088388321 : Int) = (2981164194919475712225 : Int) * 1044911589361 * 1044911589361 := rfl
  have hBridge8 : (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogY) = N3.frac (2981164194919475712225) (1091840229580931088388321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P02LogY ^ 2) = (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogY) := pow_two q11EdgeS002G029082P02LogY
  have hBridge10 : (q11EdgeS002G029082P02LogY ^ 2) = N3.frac (2981164194919475712225) (1091840229580931088388321) := hBridge9.trans hBridge8
  have hInt11 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1192115086931340306495728212587057226197289199041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2981164194919475712225 : Int) * (2981164194919475712225 : Int) * (1192115086931340306495728212587057226197289199041 : Int) = (8887339957069885777921071728671671014450625 : Int) * 1091840229580931088388321 * 1091840229580931088388321 := rfl
  have hBridge15 : (q11EdgeS002G029082P02LogP1 * (q11EdgeS002G029082P02LogY ^ 2)) = N3.frac (8887339957069885777921071728671671014450625) (1192115086931340306495728212587057226197289199041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1192115086931340306495728212587057226197289199041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1192115086931340306495728212587057226197289199041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8887339957069885777921071728671671014450625 : Int) * 1192115086931340306495728212587057226197289199041 = (8887339957069885777921071728671671014450625 : Int) * 1192115086931340306495728212587057226197289199041 := rfl
  have hBridge19 : (q11EdgeS002G029082P02LogP1 * (q11EdgeS002G029082P02LogY ^ 2)) = q11EdgeS002G029082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P02LogY ^ 2) 1 q11EdgeS002G029082P02LogP1 q11EdgeS002G029082P02LogP2 q11EdgeS002G029082P02LogP1_exact hBridge19
theorem q11EdgeS002G029082P02LogP3_exact : (q11EdgeS002G029082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G029082P02LogP3 := by
  have hBridge1 : q11EdgeS002G029082P02LogP3 = N3.frac (26494619668093933873620668945375044417983556490114126688971390625) (1301599210202006222456387507375895101336575162633223986572694225668800161) := rfl
  have hBridge2 : q11EdgeS002G029082P02LogP2 = N3.frac (8887339957069885777921071728671671014450625) (1192115086931340306495728212587057226197289199041) := rfl
  have hBridge3 : q11EdgeS002G029082P02LogY = N3.frac (-54600038415) (1044911589361) := rfl
  have hInt4 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54600038415 : Int) * (-54600038415 : Int) * (1091840229580931088388321 : Int) = (2981164194919475712225 : Int) * 1044911589361 * 1044911589361 := rfl
  have hBridge8 : (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogY) = N3.frac (2981164194919475712225) (1091840229580931088388321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P02LogY ^ 2) = (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogY) := pow_two q11EdgeS002G029082P02LogY
  have hBridge10 : (q11EdgeS002G029082P02LogY ^ 2) = N3.frac (2981164194919475712225) (1091840229580931088388321) := hBridge9.trans hBridge8
  have hInt11 : (1192115086931340306495728212587057226197289199041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1301599210202006222456387507375895101336575162633223986572694225668800161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8887339957069885777921071728671671014450625 : Int) * (2981164194919475712225 : Int) * (1301599210202006222456387507375895101336575162633223986572694225668800161 : Int) = (26494619668093933873620668945375044417983556490114126688971390625 : Int) * 1192115086931340306495728212587057226197289199041 * 1091840229580931088388321 := rfl
  have hBridge15 : (q11EdgeS002G029082P02LogP2 * (q11EdgeS002G029082P02LogY ^ 2)) = N3.frac (26494619668093933873620668945375044417983556490114126688971390625) (1301599210202006222456387507375895101336575162633223986572694225668800161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1301599210202006222456387507375895101336575162633223986572694225668800161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1301599210202006222456387507375895101336575162633223986572694225668800161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26494619668093933873620668945375044417983556490114126688971390625 : Int) * 1301599210202006222456387507375895101336575162633223986572694225668800161 = (26494619668093933873620668945375044417983556490114126688971390625 : Int) * 1301599210202006222456387507375895101336575162633223986572694225668800161 := rfl
  have hBridge19 : (q11EdgeS002G029082P02LogP2 * (q11EdgeS002G029082P02LogY ^ 2)) = q11EdgeS002G029082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P02LogY ^ 2) 2 q11EdgeS002G029082P02LogP2 q11EdgeS002G029082P02LogP3 q11EdgeS002G029082P02LogP2_exact hBridge19
theorem q11EdgeS002G029082P02LogP4_exact : (q11EdgeS002G029082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G029082P02LogP4 := by
  have hBridge1 : q11EdgeS002G029082P02LogP4 = N3.frac (78984811512530959182092822354929242038081806875070990660827492230513131697570562890625) (1421138380489317056014237560065248982043278051090213345576239347697469265240465668590239315319681) := rfl
  have hBridge2 : q11EdgeS002G029082P02LogP3 = N3.frac (26494619668093933873620668945375044417983556490114126688971390625) (1301599210202006222456387507375895101336575162633223986572694225668800161) := rfl
  have hBridge3 : q11EdgeS002G029082P02LogY = N3.frac (-54600038415) (1044911589361) := rfl
  have hInt4 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54600038415 : Int) * (-54600038415 : Int) * (1091840229580931088388321 : Int) = (2981164194919475712225 : Int) * 1044911589361 * 1044911589361 := rfl
  have hBridge8 : (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogY) = N3.frac (2981164194919475712225) (1091840229580931088388321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P02LogY ^ 2) = (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogY) := pow_two q11EdgeS002G029082P02LogY
  have hBridge10 : (q11EdgeS002G029082P02LogY ^ 2) = N3.frac (2981164194919475712225) (1091840229580931088388321) := hBridge9.trans hBridge8
  have hInt11 : (1301599210202006222456387507375895101336575162633223986572694225668800161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1421138380489317056014237560065248982043278051090213345576239347697469265240465668590239315319681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26494619668093933873620668945375044417983556490114126688971390625 : Int) * (2981164194919475712225 : Int) * (1421138380489317056014237560065248982043278051090213345576239347697469265240465668590239315319681 : Int) = (78984811512530959182092822354929242038081806875070990660827492230513131697570562890625 : Int) * 1301599210202006222456387507375895101336575162633223986572694225668800161 * 1091840229580931088388321 := rfl
  have hBridge15 : (q11EdgeS002G029082P02LogP3 * (q11EdgeS002G029082P02LogY ^ 2)) = N3.frac (78984811512530959182092822354929242038081806875070990660827492230513131697570562890625) (1421138380489317056014237560065248982043278051090213345576239347697469265240465668590239315319681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1421138380489317056014237560065248982043278051090213345576239347697469265240465668590239315319681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1421138380489317056014237560065248982043278051090213345576239347697469265240465668590239315319681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78984811512530959182092822354929242038081806875070990660827492230513131697570562890625 : Int) * 1421138380489317056014237560065248982043278051090213345576239347697469265240465668590239315319681 = (78984811512530959182092822354929242038081806875070990660827492230513131697570562890625 : Int) * 1421138380489317056014237560065248982043278051090213345576239347697469265240465668590239315319681 := rfl
  have hBridge19 : (q11EdgeS002G029082P02LogP3 * (q11EdgeS002G029082P02LogY ^ 2)) = q11EdgeS002G029082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P02LogY ^ 2) 3 q11EdgeS002G029082P02LogP3 q11EdgeS002G029082P02LogP4 q11EdgeS002G029082P02LogP3_exact hBridge19
theorem q11EdgeS002G029082P02LogP5_exact : (q11EdgeS002G029082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G029082P02LogP5 := by
  have hBridge1 : q11EdgeS002G029082P02LogP5 = N3.frac (235466692023620893650572431195235017068348033661229348515438118983719624290115514522795304897301576650390625) (1551656055619728532620265771619342761263824780904403770155202307423942913054423730500138266231661731768616672307181845601) := rfl
  have hBridge2 : q11EdgeS002G029082P02LogP4 = N3.frac (78984811512530959182092822354929242038081806875070990660827492230513131697570562890625) (1421138380489317056014237560065248982043278051090213345576239347697469265240465668590239315319681) := rfl
  have hBridge3 : q11EdgeS002G029082P02LogY = N3.frac (-54600038415) (1044911589361) := rfl
  have hInt4 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54600038415 : Int) * (-54600038415 : Int) * (1091840229580931088388321 : Int) = (2981164194919475712225 : Int) * 1044911589361 * 1044911589361 := rfl
  have hBridge8 : (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogY) = N3.frac (2981164194919475712225) (1091840229580931088388321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P02LogY ^ 2) = (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogY) := pow_two q11EdgeS002G029082P02LogY
  have hBridge10 : (q11EdgeS002G029082P02LogY ^ 2) = N3.frac (2981164194919475712225) (1091840229580931088388321) := hBridge9.trans hBridge8
  have hInt11 : (1421138380489317056014237560065248982043278051090213345576239347697469265240465668590239315319681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1551656055619728532620265771619342761263824780904403770155202307423942913054423730500138266231661731768616672307181845601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78984811512530959182092822354929242038081806875070990660827492230513131697570562890625 : Int) * (2981164194919475712225 : Int) * (1551656055619728532620265771619342761263824780904403770155202307423942913054423730500138266231661731768616672307181845601 : Int) = (235466692023620893650572431195235017068348033661229348515438118983719624290115514522795304897301576650390625 : Int) * 1421138380489317056014237560065248982043278051090213345576239347697469265240465668590239315319681 * 1091840229580931088388321 := rfl
  have hBridge15 : (q11EdgeS002G029082P02LogP4 * (q11EdgeS002G029082P02LogY ^ 2)) = N3.frac (235466692023620893650572431195235017068348033661229348515438118983719624290115514522795304897301576650390625) (1551656055619728532620265771619342761263824780904403770155202307423942913054423730500138266231661731768616672307181845601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1551656055619728532620265771619342761263824780904403770155202307423942913054423730500138266231661731768616672307181845601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1551656055619728532620265771619342761263824780904403770155202307423942913054423730500138266231661731768616672307181845601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (235466692023620893650572431195235017068348033661229348515438118983719624290115514522795304897301576650390625 : Int) * 1551656055619728532620265771619342761263824780904403770155202307423942913054423730500138266231661731768616672307181845601 = (235466692023620893650572431195235017068348033661229348515438118983719624290115514522795304897301576650390625 : Int) * 1551656055619728532620265771619342761263824780904403770155202307423942913054423730500138266231661731768616672307181845601 := rfl
  have hBridge19 : (q11EdgeS002G029082P02LogP4 * (q11EdgeS002G029082P02LogY ^ 2)) = q11EdgeS002G029082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P02LogY ^ 2) 4 q11EdgeS002G029082P02LogP4 q11EdgeS002G029082P02LogP5 q11EdgeS002G029082P02LogP4_exact hBridge19
theorem q11EdgeS002G029082P02LogP6_exact : (q11EdgeS002G029082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G029082P02LogP6 := by
  have hBridge1 : q11EdgeS002G029082P02LogP6 = N3.frac (701964871356949914735052027195514322751326534026342999571008306132281823729294934743107732494517851498223385034514599746337890625) (1694160503998486379169442992019767990359405315045451824923606061812228812014609044324073966046711496868720104070743147686110097214834105353625921) := rfl
  have hBridge2 : q11EdgeS002G029082P02LogP5 = N3.frac (235466692023620893650572431195235017068348033661229348515438118983719624290115514522795304897301576650390625) (1551656055619728532620265771619342761263824780904403770155202307423942913054423730500138266231661731768616672307181845601) := rfl
  have hBridge3 : q11EdgeS002G029082P02LogY = N3.frac (-54600038415) (1044911589361) := rfl
  have hInt4 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54600038415 : Int) * (-54600038415 : Int) * (1091840229580931088388321 : Int) = (2981164194919475712225 : Int) * 1044911589361 * 1044911589361 := rfl
  have hBridge8 : (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogY) = N3.frac (2981164194919475712225) (1091840229580931088388321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P02LogY ^ 2) = (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogY) := pow_two q11EdgeS002G029082P02LogY
  have hBridge10 : (q11EdgeS002G029082P02LogY ^ 2) = N3.frac (2981164194919475712225) (1091840229580931088388321) := hBridge9.trans hBridge8
  have hInt11 : (1551656055619728532620265771619342761263824780904403770155202307423942913054423730500138266231661731768616672307181845601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1694160503998486379169442992019767990359405315045451824923606061812228812014609044324073966046711496868720104070743147686110097214834105353625921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (235466692023620893650572431195235017068348033661229348515438118983719624290115514522795304897301576650390625 : Int) * (2981164194919475712225 : Int) * (1694160503998486379169442992019767990359405315045451824923606061812228812014609044324073966046711496868720104070743147686110097214834105353625921 : Int) = (701964871356949914735052027195514322751326534026342999571008306132281823729294934743107732494517851498223385034514599746337890625 : Int) * 1551656055619728532620265771619342761263824780904403770155202307423942913054423730500138266231661731768616672307181845601 * 1091840229580931088388321 := rfl
  have hBridge15 : (q11EdgeS002G029082P02LogP5 * (q11EdgeS002G029082P02LogY ^ 2)) = N3.frac (701964871356949914735052027195514322751326534026342999571008306132281823729294934743107732494517851498223385034514599746337890625) (1694160503998486379169442992019767990359405315045451824923606061812228812014609044324073966046711496868720104070743147686110097214834105353625921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1694160503998486379169442992019767990359405315045451824923606061812228812014609044324073966046711496868720104070743147686110097214834105353625921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1694160503998486379169442992019767990359405315045451824923606061812228812014609044324073966046711496868720104070743147686110097214834105353625921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (701964871356949914735052027195514322751326534026342999571008306132281823729294934743107732494517851498223385034514599746337890625 : Int) * 1694160503998486379169442992019767990359405315045451824923606061812228812014609044324073966046711496868720104070743147686110097214834105353625921 = (701964871356949914735052027195514322751326534026342999571008306132281823729294934743107732494517851498223385034514599746337890625 : Int) * 1694160503998486379169442992019767990359405315045451824923606061812228812014609044324073966046711496868720104070743147686110097214834105353625921 := rfl
  have hBridge19 : (q11EdgeS002G029082P02LogP5 * (q11EdgeS002G029082P02LogY ^ 2)) = q11EdgeS002G029082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P02LogY ^ 2) 5 q11EdgeS002G029082P02LogP5 q11EdgeS002G029082P02LogP6 q11EdgeS002G029082P02LogP5_exact hBridge19
def q11EdgeS002G029082P02LogPositive : QI := ⟨((1409235880887 : Rat) / 1099511627776), ((1409235880889 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G029082P02LogPositive_exact : logPos q11EdgeS002G029082P02LogArgument q11EdgeS002G029082P02LogK = q11EdgeS002G029082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G029082P02LogArgument q11EdgeS002G029082P02LogK q11EdgeS002G029082P02LogDown q11EdgeS002G029082P02LogUp q11EdgeS002G029082P02LogY q11EdgeS002G029082P02LogH0 q11EdgeS002G029082P02LogP6 q11EdgeS002G029082P02LogPositive
    q11EdgeS002G029082P02LogDown_exact q11EdgeS002G029082P02LogUp_exact q11EdgeS002G029082P02LogY_exact q11EdgeS002G029082P02LogH0_exact q11EdgeS002G029082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P02LogDown = N3.frac (495155775473) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G029082P02LogUp = N3.frac (990311550947) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G029082P02LogY = N3.frac (-54600038415) (1044911589361) := rfl
  have hBridge7 : q11EdgeS002G029082P02LogH0 = N3.frac (119586435376947270342002268432646316315934464926225236764725994178061192430197587193174339121681562105021132339451291681052) (119477516282719097011760464414689392617314508129639090301950577671643604305190627248510646499837953346183483767653002111277) := rfl
  have hBridge8 : q11EdgeS002G029082P02LogP6 = N3.frac (701964871356949914735052027195514322751326534026342999571008306132281823729294934743107732494517851498223385034514599746337890625) (1694160503998486379169442992019767990359405315045451824923606061812228812014609044324073966046711496868720104070743147686110097214834105353625921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (495155775473 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495155775472 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G029082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1044911589361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1044911589360 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-54600038415 : Int) * 1 < (0 : Int) * 1044911589361 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54600038414 rfl
  have hBridge16 : q11EdgeS002G029082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G029082P02LogY) = N3.frac (54600038415) (1044911589361) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-54600038415) (1044911589361))
  have hInt18 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (119477516282719097011760464414689392617314508129639090301950577671643604305190627248510646499837953346183483767653002111277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (124843441431880768277265372580176575834905842337345137278725379513349197355687320420321773954275307459909952267186242876837538651323997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-54600038415 : Int) * (119586435376947270342002268432646316315934464926225236764725994178061192430197587193174339121681562105021132339451291681052 : Int) * (124843441431880768277265372580176575834905842337345137278725379513349197355687320420321773954275307459909952267186242876837538651323997 : Int) = (-6529423965494235966102714044439630710958263061594368068296509599071207456909495466787630941836050650331362090120839345806809127612580 : Int) * 1044911589361 * 119477516282719097011760464414689392617314508129639090301950577671643604305190627248510646499837953346183483767653002111277 := rfl
  have hBridge22 : (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogH0) = N3.frac (-6529423965494235966102714044439630710958263061594368068296509599071207456909495466787630941836050650331362090120839345806809127612580) (124843441431880768277265372580176575834905842337345137278725379513349197355687320420321773954275307459909952267186242876837538651323997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (124843441431880768277265372580176575834905842337345137278725379513349197355687320420321773954275307459909952267186242876837538651323997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124843441431880768277265372580176575834905842337345137278725379513349197355687320420321773954275307459909952267186242876837538651323997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6529423965494235966102714044439630710958263061594368068296509599071207456909495466787630941836050650331362090120839345806809127612580 : Int) * (124843441431880768277265372580176575834905842337345137278725379513349197355687320420321773954275307459909952267186242876837538651323997 : Int) = (-13058847930988471932205428088879261421916526123188736136593019198142414913818990933575261883672101300662724180241678691613618255225160 : Int) * 1 * 124843441431880768277265372580176575834905842337345137278725379513349197355687320420321773954275307459909952267186242876837538651323997 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogH0)) = N3.frac (-13058847930988471932205428088879261421916526123188736136593019198142414913818990933575261883672101300662724180241678691613618255225160) (124843441431880768277265372580176575834905842337345137278725379513349197355687320420321773954275307459909952267186242876837538651323997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1694160503998486379169442992019767990359405315045451824923606061812228812014609044324073966046711496868720104070743147686110097214834105353625921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1770247944865691197996252759916459010336919133358933992335283122455670015907982028855713423816392060160525698710413548429093251224382524491005780056357426481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54600038415 : Int) * (701964871356949914735052027195514322751326534026342999571008306132281823729294934743107732494517851498223385034514599746337890625 : Int) * (1770247944865691197996252759916459010336919133358933992335283122455670015907982028855713423816392060160525698710413548429093251224382524491005780056357426481 : Int) = (38327308942069998521764815231898706737905137250047132398543382035106667647225761997838600350684218468706262127135833247028398083695068359375 : Int) * 1044911589361 * 1694160503998486379169442992019767990359405315045451824923606061812228812014609044324073966046711496868720104070743147686110097214834105353625921 := rfl
  have hBridge32 : ((-q11EdgeS002G029082P02LogY) * q11EdgeS002G029082P02LogP6) = N3.frac (38327308942069998521764815231898706737905137250047132398543382035106667647225761997838600350684218468706262127135833247028398083695068359375) (1770247944865691197996252759916459010336919133358933992335283122455670015907982028855713423816392060160525698710413548429093251224382524491005780056357426481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1044911589361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-54600038415 : Int) * (-54600038415 : Int) * (1091840229580931088388321 : Int) = (2981164194919475712225 : Int) * 1044911589361 * 1044911589361 := rfl
  have hBridge37 : (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogY) = N3.frac (2981164194919475712225) (1091840229580931088388321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G029082P02LogY ^ 2) = (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogY) := pow_two q11EdgeS002G029082P02LogY
  have hBridge39 : (q11EdgeS002G029082P02LogY ^ 2) = N3.frac (2981164194919475712225) (1091840229580931088388321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1091840229580931088388321 - (2981164194919475712225 : Int) * 1) * (1091840229580931088388321 : Int) = (1088859065386011612676096 : Int) * 1 * 1091840229580931088388321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G029082P02LogY ^ 2)) = N3.frac (1088859065386011612676096) (1091840229580931088388321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1770247944865691197996252759916459010336919133358933992335283122455670015907982028855713423816392060160525698710413548429093251224382524491005780056357426481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1091840229580931088388321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1765414453988194450610634665939769262716074525624913675897954620141653727741181578218952112283029404455485343086080869112352310362716028655208305821541728256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1088859065386011612676096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (38327308942069998521764815231898706737905137250047132398543382035106667647225761997838600350684218468706262127135833247028398083695068359375 : Int) * 1091840229580931088388321 * (1765414453988194450610634665939769262716074525624913675897954620141653727741181578218952112283029404455485343086080869112352310362716028655208305821541728256 : Int) = (38327308942069998521764815231898706737905137250047132398543382035106667647225761997838600350684218468706262127135833247028398083695068359375 : Int) * 1770247944865691197996252759916459010336919133358933992335283122455670015907982028855713423816392060160525698710413548429093251224382524491005780056357426481 * (1088859065386011612676096 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G029082P02LogY) * q11EdgeS002G029082P02LogP6) / ((1 : Rat) - (q11EdgeS002G029082P02LogY ^ 2))) = N3.frac (38327308942069998521764815231898706737905137250047132398543382035106667647225761997838600350684218468706262127135833247028398083695068359375) (1765414453988194450610634665939769262716074525624913675897954620141653727741181578218952112283029404455485343086080869112352310362716028655208305821541728256) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1765414453988194450610634665939769262716074525624913675897954620141653727741181578218952112283029404455485343086080869112352310362716028655208305821541728256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (882707226994097225305317332969884631358037262812456837948977310070826863870590789109476056141514702227742671543040434556176155181358014327604152910770864128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (38327308942069998521764815231898706737905137250047132398543382035106667647225761997838600350684218468706262127135833247028398083695068359375 : Int) * (882707226994097225305317332969884631358037262812456837948977310070826863870590789109476056141514702227742671543040434556176155181358014327604152910770864128 : Int) = (38327308942069998521764815231898706737905137250047132398543382035106667647225761997838600350684218468706262127135833247028398083695068359375 : Int) * 1 * 1765414453988194450610634665939769262716074525624913675897954620141653727741181578218952112283029404455485343086080869112352310362716028655208305821541728256 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G029082P02LogY) * q11EdgeS002G029082P02LogP6) / ((1 : Rat) - (q11EdgeS002G029082P02LogY ^ 2)))) = N3.frac (38327308942069998521764815231898706737905137250047132398543382035106667647225761997838600350684218468706262127135833247028398083695068359375) (882707226994097225305317332969884631358037262812456837948977310070826863870590789109476056141514702227742671543040434556176155181358014327604152910770864128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G029082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G029082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G029082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G029082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((990311550947 : Int) * 549755813888 - (495155775473 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G029082P02LogUp - q11EdgeS002G029082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (990311550946 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (495155775473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (990311550946 : Int) = (1 : Int) * 1099511627776 * (495155775473 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G029082P02LogUp - q11EdgeS002G029082P02LogDown) / q11EdgeS002G029082P02LogDown) = N3.frac (1) (990311550946) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (124843441431880768277265372580176575834905842337345137278725379513349197355687320420321773954275307459909952267186242876837538651323997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (882707226994097225305317332969884631358037262812456837948977310070826863870590789109476056141514702227742671543040434556176155181358014327604152910770864128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (67968456478545486348509434638681116614568869236559176522071252875453668518035490761429656322896632071536185708814113460825563948964567103225519774129356537856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-13058847930988471932205428088879261421916526123188736136593019198142414913818990933575261883672101300662724180241678691613618255225160 : Int) * 882707226994097225305317332969884631358037262812456837948977310070826863870590789109476056141514702227742671543040434556176155181358014327604152910770864128 - (38327308942069998521764815231898706737905137250047132398543382035106667647225761997838600350684218468706262127135833247028398083695068359375 : Int) * 124843441431880768277265372580176575834905842337345137278725379513349197355687320420321773954275307459909952267186242876837538651323997) * (67968456478545486348509434638681116614568869236559176522071252875453668518035490761429656322896632071536185708814113460825563948964567103225519774129356537856 : Int) = (-7109622476577082462909141275139267886377434469483261597088896969493562145605865173923229177304413456617138148809888872522264701135110392492998585741578559555 : Int) * 124843441431880768277265372580176575834905842337345137278725379513349197355687320420321773954275307459909952267186242876837538651323997 * 882707226994097225305317332969884631358037262812456837948977310070826863870590789109476056141514702227742671543040434556176155181358014327604152910770864128 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082P02LogY) * q11EdgeS002G029082P02LogP6) / ((1 : Rat) - (q11EdgeS002G029082P02LogY ^ 2))))) = N3.frac (-7109622476577082462909141275139267886377434469483261597088896969493562145605865173923229177304413456617138148809888872522264701135110392492998585741578559555) (67968456478545486348509434638681116614568869236559176522071252875453668518035490761429656322896632071536185708814113460825563948964567103225519774129356537856) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G029082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (67968456478545486348509434638681116614568869236559176522071252875453668518035490761429656322896632071536185708814113460825563948964567103225519774129356537856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (32409885634682410406355588263836439425739702814368808995280863225676378497140641575541332398842159305351345877081925135052473043901713897335777175011328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7109622476577082462909141275139267886377434469483261597088896969493562145605865173923229177304413456617138148809888872522264701135110392492998585741578559555 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 67968456478545486348509434638681116614568869236559176522071252875453668518035490761429656322896632071536185708814113460825563948964567103225519774129356537856) * (32409885634682410406355588263836439425739702814368808995280863225676378497140641575541332398842159305351345877081925135052473043901713897335777175011328000000000000000000000 : Int) = (41539509522272693182199756394530645211172940093906345677921666022322397329516317707842387370423256933764096665019411695999183653378881001416705671297344406421150345280542177 : Int) * 67968456478545486348509434638681116614568869236559176522071252875453668518035490761429656322896632071536185708814113460825563948964567103225519774129356537856 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082P02LogY) * q11EdgeS002G029082P02LogP6) / ((1 : Rat) - (q11EdgeS002G029082P02LogY ^ 2))))) + ((q11EdgeS002G029082P02LogK : Rat) * L2.lo)) = N3.frac (41539509522272693182199756394530645211172940093906345677921666022322397329516317707842387370423256933764096665019411695999183653378881001416705671297344406421150345280542177) (32409885634682410406355588263836439425739702814368808995280863225676378497140641575541332398842159305351345877081925135052473043901713897335777175011328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (124843441431880768277265372580176575834905842337345137278725379513349197355687320420321773954275307459909952267186242876837538651323997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (882707226994097225305317332969884631358037262812456837948977310070826863870590789109476056141514702227742671543040434556176155181358014327604152910770864128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (67968456478545486348509434638681116614568869236559176522071252875453668518035490761429656322896632071536185708814113460825563948964567103225519774129356537856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-13058847930988471932205428088879261421916526123188736136593019198142414913818990933575261883672101300662724180241678691613618255225160 : Int) * 882707226994097225305317332969884631358037262812456837948977310070826863870590789109476056141514702227742671543040434556176155181358014327604152910770864128 + (38327308942069998521764815231898706737905137250047132398543382035106667647225761997838600350684218468706262127135833247028398083695068359375 : Int) * 124843441431880768277265372580176575834905842337345137278725379513349197355687320420321773954275307459909952267186242876837538651323997) * (67968456478545486348509434638681116614568869236559176522071252875453668518035490761429656322896632071536185708814113460825563948964567103225519774129356537856 : Int) = (-7109622476577076560503564196359495534595888757082423959697760462235172769925031767496411504537065789472684143440244691757897122216790350119693696701051215805 : Int) * 124843441431880768277265372580176575834905842337345137278725379513349197355687320420321773954275307459909952267186242876837538651323997 * 882707226994097225305317332969884631358037262812456837948977310070826863870590789109476056141514702227742671543040434556176155181358014327604152910770864128 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082P02LogY) * q11EdgeS002G029082P02LogP6) / ((1 : Rat) - (q11EdgeS002G029082P02LogY ^ 2))))) = N3.frac (-7109622476577076560503564196359495534595888757082423959697760462235172769925031767496411504537065789472684143440244691757897122216790350119693696701051215805) (67968456478545486348509434638681116614568869236559176522071252875453668518035490761429656322896632071536185708814113460825563948964567103225519774129356537856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (67968456478545486348509434638681116614568869236559176522071252875453668518035490761429656322896632071536185708814113460825563948964567103225519774129356537856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (990311550946 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (67968456478545486348509434638681116614568869236559176522071252875453668518035490761429656322896632071536185708814113460825563948964567103225519774129356537856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7109622476577076560503564196359495534595888757082423959697760462235172769925031767496411504537065789472684143440244691757897122216790350119693696701051215805 : Int) * 990311550946 + (1 : Int) * 67968456478545486348509434638681116614568869236559176522071252875453668518035490761429656322896632071536185708814113460825563948964567103225519774129356537856) * (67968456478545486348509434638681116614568869236559176522071252875453668518035490761429656322896632071536185708814113460825563948964567103225519774129356537856 : Int) = (-7109622476508443152750601724484652778046114225099552345223747078033348009403428798143384084273749950377603561690400458018058918428357686514884414881530945469 : Int) * 67968456478545486348509434638681116614568869236559176522071252875453668518035490761429656322896632071536185708814113460825563948964567103225519774129356537856 * 990311550946 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082P02LogY) * q11EdgeS002G029082P02LogP6) / ((1 : Rat) - (q11EdgeS002G029082P02LogY ^ 2))))) + ((q11EdgeS002G029082P02LogUp - q11EdgeS002G029082P02LogDown) / q11EdgeS002G029082P02LogDown)) = N3.frac (-7109622476508443152750601724484652778046114225099552345223747078033348009403428798143384084273749950377603561690400458018058918428357686514884414881530945469) (67968456478545486348509434638681116614568869236559176522071252875453668518035490761429656322896632071536185708814113460825563948964567103225519774129356537856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G029082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (67968456478545486348509434638681116614568869236559176522071252875453668518035490761429656322896632071536185708814113460825563948964567103225519774129356537856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (32409885634682410406355588263836439425739702814368808995280863225676378497140641575541332398842159305351345877081925135052473043901713897335777175011328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7109622476508443152750601724484652778046114225099552345223747078033348009403428798143384084273749950377603561690400458018058918428357686514884414881530945469 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 67968456478545486348509434638681116614568869236559176522071252875453668518035490761429656322896632071536185708814113460825563948964567103225519774129356537856) * (32409885634682410406355588263836439425739702814368808995280863225676378497140641575541332398842159305351345877081925135052473043901713897335777175011328000000000000000000000 : Int) = (41539509522305422955861597054440707086052938832033611362571270643224140497987930104812541384088806444606607794286761739604643893802265159026533332219383795217218078829783583 : Int) * 67968456478545486348509434638681116614568869236559176522071252875453668518035490761429656322896632071536185708814113460825563948964567103225519774129356537856 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082P02LogY) * q11EdgeS002G029082P02LogP6) / ((1 : Rat) - (q11EdgeS002G029082P02LogY ^ 2))))) + ((q11EdgeS002G029082P02LogUp - q11EdgeS002G029082P02LogDown) / q11EdgeS002G029082P02LogDown)) + ((q11EdgeS002G029082P02LogK : Rat) * L2.hi)) = N3.frac (41539509522305422955861597054440707086052938832033611362571270643224140497987930104812541384088806444606607794286761739604643893802265159026533332219383795217218078829783583) (32409885634682410406355588263836439425739702814368808995280863225676378497140641575541332398842159305351345877081925135052473043901713897335777175011328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (32409885634682410406355588263836439425739702814368808995280863225676378497140641575541332398842159305351345877081925135052473043901713897335777175011328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1409235880887 : Int) * 32409885634682410406355588263836439425739702814368808995280863225676378497140641575541332398842159305351345877081925135052473043901713897335777175011328000000000000000000000 ≤ (41539509522272693182199756394530645211172940093906345677921666022322397329516317707842387370423256933764096665019411695999183653378881001416705671297344406421150345280542177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12107300230898451398430899430392107718078849465716519011714711833104692267031421544016321780452618821143959744496994503130004768049185079796771726519586733833368413092708352 rfl
  have hInt115 : (41539509522272693182199756394530645211172940093906345677921666022322397329516317707842387370423256933764096665019411695999183653378881001416705671297344406421150345280542177 : Int) * 1099511627776 < ((1409235880887 : Int)+1) * 32409885634682410406355588263836439425739702814368808995280863225676378497140641575541332398842159305351345877081925135052473043901713897335777175011328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20302585403783959007924688833444331707660853348652289983566151392571686230109220031525010618389540484207386132584930631922468275852528817539005448491741266166631586907291647 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082P02LogY) * q11EdgeS002G029082P02LogP6) / ((1 : Rat) - (q11EdgeS002G029082P02LogY ^ 2))))) + ((q11EdgeS002G029082P02LogK : Rat) * L2.lo))) = N3.frac (1409235880887) 1099511627776 := root129_rdn_cert (1409235880887 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (32409885634682410406355588263836439425739702814368808995280863225676378497140641575541332398842159305351345877081925135052473043901713897335777175011328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1409235880889 : Int)-1) * 32409885634682410406355588263836439425739702814368808995280863225676378497140641575541332398842159305351345877081925135052473043901713897335777175011328000000000000000000000 < (41539509522305422955861597054440707086052938832033611362571270643224140497987930104812541384088806444606607794286761739604643893802265159026533332219383795217218078829783583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15684181311886517146129468976741525515474993428461582938920872729538662409885910023303080501580432435932614602039238237640962272299620137683107960260829356510832574131601407 rfl
  have hInt119 : (41539509522305422955861597054440707086052938832033611362571270643224140497987930104812541384088806444606607794286761739604643893802265159026533332219383795217218078829783583 : Int) * 1099511627776 ≤ (1409235880889 : Int) * 32409885634682410406355588263836439425739702814368808995280863225676378497140641575541332398842159305351345877081925135052473043901713897335777175011328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16725704322795893260226119287094913910264709385907226056359990496137716087254731552238251897261726869418731275042686897411510771602093759652669214750498643489167425868398592 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082P02LogY) * q11EdgeS002G029082P02LogP6) / ((1 : Rat) - (q11EdgeS002G029082P02LogY ^ 2))))) + ((q11EdgeS002G029082P02LogUp - q11EdgeS002G029082P02LogDown) / q11EdgeS002G029082P02LogDown)) + ((q11EdgeS002G029082P02LogK : Rat) * L2.hi))) = N3.frac (1409235880889) 1099511627776 := root129_rup_cert (1409235880889 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G029082P02LogPositive.lo = N3.frac (1409235880887) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G029082P02LogPositive.hi = N3.frac (1409235880889) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1409235880887 : Int) * 1099511627776 = (1409235880887 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082P02LogY) * q11EdgeS002G029082P02LogP6) / ((1 : Rat) - (q11EdgeS002G029082P02LogY ^ 2))))) + ((q11EdgeS002G029082P02LogK : Rat) * L2.lo))) = q11EdgeS002G029082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1409235880889 : Int) * 1099511627776 = (1409235880889 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G029082P02LogY * q11EdgeS002G029082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082P02LogY) * q11EdgeS002G029082P02LogP6) / ((1 : Rat) - (q11EdgeS002G029082P02LogY ^ 2))))) + ((q11EdgeS002G029082P02LogUp - q11EdgeS002G029082P02LogDown) / q11EdgeS002G029082P02LogDown)) + ((q11EdgeS002G029082P02LogK : Rat) * L2.hi))) = q11EdgeS002G029082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G029082P02LogValue : QI := ⟨((1409235880887 : Rat) / 1099511627776), ((1409235880889 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G029082P02LogValue_exact : logI q11EdgeS002G029082P02LogArgument = q11EdgeS002G029082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G029082P02LogArgument q11EdgeS002G029082P02LogK q11EdgeS002G029082P02LogPositive q11EdgeS002G029082P02LogValue q11EdgeS002G029082P02LogK_exact q11EdgeS002G029082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P02LogArgument = N3.frac (1393881788478857879170903071339753632921) (386895728095051713413007314598025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (386895728095051713413007314598025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386895728095051713413007314598024999999 rfl
  have hInt7 : (0 : Int) * 386895728095051713413007314598025000000 < (1393881788478857879170903071339753632921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1393881788478857879170903071339753632920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G029082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082P02LogPositive.lo = N3.frac (1409235880887) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G029082P02LogPositive.hi = N3.frac (1409235880889) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G029082P02LogValue.lo = N3.frac (1409235880887) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G029082P02LogValue.hi = N3.frac (1409235880889) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1409235880887 : Int) * 1099511627776 = (1409235880887 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G029082P02LogPositive.lo = q11EdgeS002G029082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1409235880889 : Int) * 1099511627776 = (1409235880889 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G029082P02LogPositive.hi = q11EdgeS002G029082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G029082P02AtanMagnitude : Rat := ((37144377453240718661 : Rat) / 3765237321875000000)
def q11EdgeS002G029082P02AtanReduced : Rat := ((3765237321875000000 : Rat) / 37144377453240718661)
def q11EdgeS002G029082P02AtanRatio : Rat := ((3765237321875000000 : Rat) / 37144377453240718661)
def q11EdgeS002G029082P02AtanDown : Rat := ((6965930143 : Rat) / 68719476736)
def q11EdgeS002G029082P02AtanUp : Rat := ((111454882289 : Rat) / 1099511627776)
def q11EdgeS002G029082P02AtanIndex : Nat := 0
theorem q11EdgeS002G029082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G029082P02AtanArgument = q11EdgeS002G029082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G029082P02AtanArgument = N3.frac (37144377453240718661) (3765237321875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt5 : (0 : Int) * 3765237321875000000 ≤ (37144377453240718661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37144377453240718661 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G029082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G029082P02AtanMagnitude = N3.frac (37144377453240718661) (3765237321875000000) := rfl
  have hInt8 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (37144377453240718661 : Int) * 3765237321875000000 = (37144377453240718661 : Int) * 3765237321875000000 := rfl
  have hBridge11 : q11EdgeS002G029082P02AtanArgument = q11EdgeS002G029082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G029082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G029082P02AtanMagnitude = q11EdgeS002G029082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G029082P02AtanMagnitude = N3.frac (37144377453240718661) (3765237321875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt5 : (1 : Int) * 3765237321875000000 < (37144377453240718661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33379140131365718660 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G029082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37144377453240718661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (37144377453240718661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3765237321875000000 * (37144377453240718661 : Int) = (3765237321875000000 : Int) * 1 * (37144377453240718661 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G029082P02AtanMagnitude) = N3.frac (3765237321875000000) (37144377453240718661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G029082P02AtanReduced = N3.frac (3765237321875000000) (37144377453240718661) := rfl
  have hInt14 : (37144377453240718661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (37144377453240718661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3765237321875000000 : Int) * 37144377453240718661 = (3765237321875000000 : Int) * 37144377453240718661 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G029082P02AtanMagnitude) = q11EdgeS002G029082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G029082P02AtanIndex_exact : atIdx q11EdgeS002G029082P02AtanReduced = q11EdgeS002G029082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G029082P02AtanReduced = N3.frac (3765237321875000000) (37144377453240718661) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (37144377453240718661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37144377453240718660 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3765237321875000000 : Int) * 8 < (1 : Int) * 37144377453240718661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7022478878240718660 rfl
  have hBridge13 : q11EdgeS002G029082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G029082P02AtanIndex]
theorem q11EdgeS002G029082P02AtanRatio_exact : (q11EdgeS002G029082P02AtanReduced - (q11EdgeS002G029082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G029082P02AtanReduced * ((q11EdgeS002G029082P02AtanIndex : Rat) / 4)) = q11EdgeS002G029082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G029082P02AtanReduced = N3.frac (3765237321875000000) (37144377453240718661) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G029082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G029082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G029082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G029082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (37144377453240718661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37144377453240718661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3765237321875000000 : Int) * 1 - (0 : Int) * 37144377453240718661) * (37144377453240718661 : Int) = (3765237321875000000 : Int) * 37144377453240718661 * 1 := rfl
  have hBridge16 : (q11EdgeS002G029082P02AtanReduced - ((q11EdgeS002G029082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (3765237321875000000) (37144377453240718661) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (37144377453240718661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3765237321875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 37144377453240718661 * 1 := rfl
  have hBridge22 : (q11EdgeS002G029082P02AtanReduced * ((q11EdgeS002G029082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G029082P02AtanReduced * ((q11EdgeS002G029082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (37144377453240718661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37144377453240718661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3765237321875000000 : Int) * 1 * (37144377453240718661 : Int) = (3765237321875000000 : Int) * 37144377453240718661 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G029082P02AtanReduced - ((q11EdgeS002G029082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082P02AtanReduced * ((q11EdgeS002G029082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3765237321875000000) (37144377453240718661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G029082P02AtanRatio = N3.frac (3765237321875000000) (37144377453240718661) := rfl
  have hInt35 : (37144377453240718661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (37144377453240718661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3765237321875000000 : Int) * 37144377453240718661 = (3765237321875000000 : Int) * 37144377453240718661 := rfl
  have hBridge38 : ((q11EdgeS002G029082P02AtanReduced - ((q11EdgeS002G029082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082P02AtanReduced * ((q11EdgeS002G029082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G029082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G029082P02AtanDown_exact : rdn q11EdgeS002G029082P02AtanRatio = q11EdgeS002G029082P02AtanDown := by
  have hBridge1 : q11EdgeS002G029082P02AtanRatio = N3.frac (3765237321875000000) (37144377453240718661) := rfl
  have hInt2 : 0 < (37144377453240718661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (111454882288 : Int) * 37144377453240718661 ≤ (3765237321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25742579909720023632 rfl
  have hInt4 : (3765237321875000000 : Int) * 1099511627776 < ((111454882288 : Int)+1) * 37144377453240718661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11401797543520695028 rfl
  have hBridge5 : (rdn q11EdgeS002G029082P02AtanRatio) = N3.frac (111454882288) 1099511627776 := root129_rdn_cert (111454882288 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082P02AtanDown = N3.frac (6965930143) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111454882288 : Int) * 68719476736 = (6965930143 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G029082P02AtanRatio) = q11EdgeS002G029082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G029082P02AtanUp_exact : rup q11EdgeS002G029082P02AtanRatio = q11EdgeS002G029082P02AtanUp := by
  have hBridge1 : q11EdgeS002G029082P02AtanRatio = N3.frac (3765237321875000000) (37144377453240718661) := rfl
  have hInt2 : 0 < (37144377453240718661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((111454882289 : Int)-1) * 37144377453240718661 < (3765237321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25742579909720023631 rfl
  have hInt4 : (3765237321875000000 : Int) * 1099511627776 ≤ (111454882289 : Int) * 37144377453240718661 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11401797543520695029 rfl
  have hBridge5 : (rup q11EdgeS002G029082P02AtanRatio) = N3.frac (111454882289) 1099511627776 := root129_rup_cert (111454882289 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082P02AtanUp = N3.frac (111454882289) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111454882289 : Int) * 1099511627776 = (111454882289 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G029082P02AtanRatio) = q11EdgeS002G029082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G029082P02AtanH0 : Rat := ((8109997944667035497509973840922790697328412814069414295682091836839183096939379936384386334487849679654498190213 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS002G029082P02AtanH1 : Rat := ((570892760480573539937601385871689051353397369480493943712911805031271700888916866234673723 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS002G029082P02AtanH2 : Rat := ((72450010963071386109708709653000617987603338542081947042849492645893 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS002G029082P02AtanH3 : Rat := ((2190277643204103763942185672837229828323650239 : Rat) / (693 * 2 ^ 144))
def q11EdgeS002G029082P02AtanH4 : Rat := ((51509313666751693346615 : Rat) / (99 * 2 ^ 72))
def q11EdgeS002G029082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082P02AtanP1 : Rat := ((48524182757156000449 : Rat) / (1 * 2 ^ 72))
def q11EdgeS002G029082P02AtanP2 : Rat := ((2354596312249875709643924451926088201601 : Rat) / (1 * 2 ^ 144))
def q11EdgeS002G029082P02AtanP3 : Rat := ((114254861774938524867221582310861210395210932668220358518849 : Rat) / (1 * 2 ^ 216))
def q11EdgeS002G029082P02AtanP4 : Rat := ((5544123793660714192834372565693631991502428300755482695662641849246574418963201 : Rat) / (1 * 2 ^ 288))
def q11EdgeS002G029082P02AtanP5 : Rat := ((269024076191889539345361488976887621929647190462263146493593206650012322342980107702795330470477249 : Rat) / (1 * 2 ^ 360))
def q11EdgeS002G029082P02AtanP6 : Rat := ((13054173439210308485028608009640415473913024286166011440404682057508018981533512890327021684315353253595093325088284801 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS002G029082P02AtanH6_exact : hsum (-q11EdgeS002G029082P02AtanDown ^ 2) 6 0 = q11EdgeS002G029082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G029082P02AtanDown = N3.frac (6965930143) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6965930143 : Int) * (6965930143 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48524182757156000449 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanDown) = N3.frac (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P02AtanDown ^ 2) = (q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanDown) := pow_two q11EdgeS002G029082P02AtanDown
  have hBridge8 : (q11EdgeS002G029082P02AtanDown ^ 2) = N3.frac (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P02AtanDown ^ 2)) = N3.frac (-48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G029082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G029082P02AtanH5_exact : hsum (-q11EdgeS002G029082P02AtanDown ^ 2) 5 1 = q11EdgeS002G029082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G029082P02AtanDown = N3.frac (6965930143) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6965930143 : Int) * (6965930143 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48524182757156000449 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanDown) = N3.frac (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P02AtanDown ^ 2) = (q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanDown) := pow_two q11EdgeS002G029082P02AtanDown
  have hBridge8 : (q11EdgeS002G029082P02AtanDown ^ 2) = N3.frac (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P02AtanDown ^ 2)) = N3.frac (-48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-48524182757156000449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P02AtanDown ^ 2)) * q11EdgeS002G029082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082P02AtanDown ^ 2)) * q11EdgeS002G029082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082P02AtanDown ^ 2)) * q11EdgeS002G029082P02AtanH6)) = q11EdgeS002G029082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P02AtanDown ^ 2) 5 0 q11EdgeS002G029082P02AtanH6 q11EdgeS002G029082P02AtanH5 q11EdgeS002G029082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cd05088fbb1b6320 : q11EdgeS002G029082P02AtanH4 = N3.frac (51509313666751693346615) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G029082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P02AtanH4_exact : hsum (-q11EdgeS002G029082P02AtanDown ^ 2) 4 2 = q11EdgeS002G029082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G029082P02AtanDown = N3.frac (6965930143) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6965930143 : Int) * (6965930143 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48524182757156000449 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanDown) = N3.frac (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P02AtanDown ^ 2) = (q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanDown) := pow_two q11EdgeS002G029082P02AtanDown
  have hBridge8 : (q11EdgeS002G029082P02AtanDown ^ 2) = N3.frac (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P02AtanDown ^ 2)) = N3.frac (-48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P02AtanH4 = N3.frac (51509313666751693346615) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_cd05088fbb1b6320
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-48524182757156000449 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-48524182757156000449 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P02AtanDown ^ 2)) * q11EdgeS002G029082P02AtanH5) = N3.frac (-48524182757156000449) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-48524182757156000449 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51509313666751693346615 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082P02AtanDown ^ 2)) * q11EdgeS002G029082P02AtanH5)) = N3.frac (51509313666751693346615) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51509313666751693346615 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51509313666751693346615 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082P02AtanDown ^ 2)) * q11EdgeS002G029082P02AtanH5)) = q11EdgeS002G029082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P02AtanDown ^ 2) 4 1 q11EdgeS002G029082P02AtanH5 q11EdgeS002G029082P02AtanH4 q11EdgeS002G029082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_18739bff5ab0e200 : q11EdgeS002G029082P02AtanH3 = N3.frac (2190277643204103763942185672837229828323650239) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G029082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P02AtanH3_exact : hsum (-q11EdgeS002G029082P02AtanDown ^ 2) 3 3 = q11EdgeS002G029082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G029082P02AtanDown = N3.frac (6965930143) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6965930143 : Int) * (6965930143 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48524182757156000449 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanDown) = N3.frac (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P02AtanDown ^ 2) = (q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanDown) := pow_two q11EdgeS002G029082P02AtanDown
  have hBridge8 : (q11EdgeS002G029082P02AtanDown ^ 2) = N3.frac (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P02AtanDown ^ 2)) = N3.frac (-48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P02AtanH3 = N3.frac (2190277643204103763942185672837229828323650239) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_18739bff5ab0e200
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P02AtanH4 = N3.frac (51509313666751693346615) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_cd05088fbb1b6320
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-48524182757156000449 : Int) * (51509313666751693346615 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-2499447350061132438550062307851137252630135 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P02AtanDown ^ 2)) * q11EdgeS002G029082P02AtanH4) = N3.frac (-2499447350061132438550062307851137252630135) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-2499447350061132438550062307851137252630135 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2190277643204103763942185672837229828323650239 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082P02AtanDown ^ 2)) * q11EdgeS002G029082P02AtanH4)) = N3.frac (2190277643204103763942185672837229828323650239) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2190277643204103763942185672837229828323650239 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2190277643204103763942185672837229828323650239 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082P02AtanDown ^ 2)) * q11EdgeS002G029082P02AtanH4)) = q11EdgeS002G029082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P02AtanDown ^ 2) 3 2 q11EdgeS002G029082P02AtanH4 q11EdgeS002G029082P02AtanH3 q11EdgeS002G029082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b3343b38390a27da : q11EdgeS002G029082P02AtanH2 = N3.frac (72450010963071386109708709653000617987603338542081947042849492645893) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G029082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P02AtanH2_exact : hsum (-q11EdgeS002G029082P02AtanDown ^ 2) 2 4 = q11EdgeS002G029082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G029082P02AtanDown = N3.frac (6965930143) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6965930143 : Int) * (6965930143 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48524182757156000449 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanDown) = N3.frac (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P02AtanDown ^ 2) = (q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanDown) := pow_two q11EdgeS002G029082P02AtanDown
  have hBridge8 : (q11EdgeS002G029082P02AtanDown ^ 2) = N3.frac (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P02AtanDown ^ 2)) = N3.frac (-48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P02AtanH2 = N3.frac (72450010963071386109708709653000617987603338542081947042849492645893) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_b3343b38390a27da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P02AtanH3 = N3.frac (2190277643204103763942185672837229828323650239) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_18739bff5ab0e200
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-48524182757156000449 : Int) * (2190277643204103763942185672837229828323650239 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-106281432647748854389696706356598321878192514099717411277602957311 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P02AtanDown ^ 2)) * q11EdgeS002G029082P02AtanH3) = N3.frac (-106281432647748854389696706356598321878192514099717411277602957311) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-106281432647748854389696706356598321878192514099717411277602957311 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72450010963071386109708709653000617987603338542081947042849492645893 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082P02AtanDown ^ 2)) * q11EdgeS002G029082P02AtanH3)) = N3.frac (72450010963071386109708709653000617987603338542081947042849492645893) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72450010963071386109708709653000617987603338542081947042849492645893 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72450010963071386109708709653000617987603338542081947042849492645893 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082P02AtanDown ^ 2)) * q11EdgeS002G029082P02AtanH3)) = q11EdgeS002G029082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P02AtanDown ^ 2) 2 3 q11EdgeS002G029082P02AtanH3 q11EdgeS002G029082P02AtanH2 q11EdgeS002G029082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_24414dc3e1843354 : q11EdgeS002G029082P02AtanH1 = N3.frac (570892760480573539937601385871689051353397369480493943712911805031271700888916866234673723) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G029082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P02AtanH1_exact : hsum (-q11EdgeS002G029082P02AtanDown ^ 2) 1 5 = q11EdgeS002G029082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G029082P02AtanDown = N3.frac (6965930143) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6965930143 : Int) * (6965930143 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48524182757156000449 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanDown) = N3.frac (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P02AtanDown ^ 2) = (q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanDown) := pow_two q11EdgeS002G029082P02AtanDown
  have hBridge8 : (q11EdgeS002G029082P02AtanDown ^ 2) = N3.frac (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P02AtanDown ^ 2)) = N3.frac (-48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P02AtanH1 = N3.frac (570892760480573539937601385871689051353397369480493943712911805031271700888916866234673723) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_24414dc3e1843354
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P02AtanH2 = N3.frac (72450010963071386109708709653000617987603338542081947042849492645893) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_b3343b38390a27da
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-48524182757156000449 : Int) * (72450010963071386109708709653000617987603338542081947042849492645893 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-3515577572730031751865110737889018962629484690442669930824088280327518160559182506005957 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P02AtanDown ^ 2)) * q11EdgeS002G029082P02AtanH2) = N3.frac (-3515577572730031751865110737889018962629484690442669930824088280327518160559182506005957) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-3515577572730031751865110737889018962629484690442669930824088280327518160559182506005957 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (570892760480573539937601385871689051353397369480493943712911805031271700888916866234673723 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082P02AtanDown ^ 2)) * q11EdgeS002G029082P02AtanH2)) = N3.frac (570892760480573539937601385871689051353397369480493943712911805031271700888916866234673723) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (570892760480573539937601385871689051353397369480493943712911805031271700888916866234673723 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (570892760480573539937601385871689051353397369480493943712911805031271700888916866234673723 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082P02AtanDown ^ 2)) * q11EdgeS002G029082P02AtanH2)) = q11EdgeS002G029082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P02AtanDown ^ 2) 1 4 q11EdgeS002G029082P02AtanH2 q11EdgeS002G029082P02AtanH1 q11EdgeS002G029082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_114f1c409df28f8b : q11EdgeS002G029082P02AtanH0 = N3.frac (8109997944667035497509973840922790697328412814069414295682091836839183096939379936384386334487849679654498190213) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G029082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P02AtanH0_exact : hsum (-q11EdgeS002G029082P02AtanDown ^ 2) 0 6 = q11EdgeS002G029082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G029082P02AtanDown = N3.frac (6965930143) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6965930143 : Int) * (6965930143 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48524182757156000449 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanDown) = N3.frac (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P02AtanDown ^ 2) = (q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanDown) := pow_two q11EdgeS002G029082P02AtanDown
  have hBridge8 : (q11EdgeS002G029082P02AtanDown ^ 2) = N3.frac (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P02AtanDown ^ 2)) = N3.frac (-48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P02AtanH0 = N3.frac (8109997944667035497509973840922790697328412814069414295682091836839183096939379936384386334487849679654498190213) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_114f1c409df28f8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P02AtanH1 = N3.frac (570892760480573539937601385871689051353397369480493943712911805031271700888916866234673723) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_24414dc3e1843354
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-48524182757156000449 : Int) * (570892760480573539937601385871689051353397369480493943712911805031271700888916866234673723 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-27702104644296637127076426952262102528327217897914056318671379519921175082738320217330694915373876351156501627 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P02AtanDown ^ 2)) * q11EdgeS002G029082P02AtanH1) = N3.frac (-27702104644296637127076426952262102528327217897914056318671379519921175082738320217330694915373876351156501627) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-27702104644296637127076426952262102528327217897914056318671379519921175082738320217330694915373876351156501627 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8109997944667035497509973840922790697328412814069414295682091836839183096939379936384386334487849679654498190213 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082P02AtanDown ^ 2)) * q11EdgeS002G029082P02AtanH1)) = N3.frac (8109997944667035497509973840922790697328412814069414295682091836839183096939379936384386334487849679654498190213) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8109997944667035497509973840922790697328412814069414295682091836839183096939379936384386334487849679654498190213 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8109997944667035497509973840922790697328412814069414295682091836839183096939379936384386334487849679654498190213 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082P02AtanDown ^ 2)) * q11EdgeS002G029082P02AtanH1)) = q11EdgeS002G029082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P02AtanDown ^ 2) 0 5 q11EdgeS002G029082P02AtanH1 q11EdgeS002G029082P02AtanH0 q11EdgeS002G029082P02AtanH1_exact hBridge33
theorem q11EdgeS002G029082P02AtanP0_exact : (q11EdgeS002G029082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G029082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G029082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8019108a65da98c7 : q11EdgeS002G029082P02AtanP1 = N3.frac (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G029082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P02AtanP1_exact : (q11EdgeS002G029082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G029082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G029082P02AtanP1 = N3.frac (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_8019108a65da98c7
  have hBridge2 : q11EdgeS002G029082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082P02AtanDown = N3.frac (6965930143) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6965930143 : Int) * (6965930143 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48524182757156000449 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanDown) = N3.frac (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P02AtanDown ^ 2) = (q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanDown) := pow_two q11EdgeS002G029082P02AtanDown
  have hBridge10 : (q11EdgeS002G029082P02AtanDown ^ 2) = N3.frac (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (48524182757156000449 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48524182757156000449 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P02AtanP0 * (q11EdgeS002G029082P02AtanDown ^ 2)) = N3.frac (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48524182757156000449 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (48524182757156000449 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P02AtanP0 * (q11EdgeS002G029082P02AtanDown ^ 2)) = q11EdgeS002G029082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P02AtanDown ^ 2) 0 q11EdgeS002G029082P02AtanP0 q11EdgeS002G029082P02AtanP1 q11EdgeS002G029082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_710edf2b7fd2d960 : q11EdgeS002G029082P02AtanP2 = N3.frac (2354596312249875709643924451926088201601) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G029082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P02AtanP2_exact : (q11EdgeS002G029082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G029082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G029082P02AtanP2 = N3.frac (2354596312249875709643924451926088201601) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_710edf2b7fd2d960
  have hBridge2 : q11EdgeS002G029082P02AtanP1 = N3.frac (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_8019108a65da98c7
  have hBridge3 : q11EdgeS002G029082P02AtanDown = N3.frac (6965930143) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6965930143 : Int) * (6965930143 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48524182757156000449 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanDown) = N3.frac (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P02AtanDown ^ 2) = (q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanDown) := pow_two q11EdgeS002G029082P02AtanDown
  have hBridge10 : (q11EdgeS002G029082P02AtanDown ^ 2) = N3.frac (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48524182757156000449 : Int) * (48524182757156000449 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (2354596312249875709643924451926088201601 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P02AtanP1 * (q11EdgeS002G029082P02AtanDown ^ 2)) = N3.frac (2354596312249875709643924451926088201601) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2354596312249875709643924451926088201601 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (2354596312249875709643924451926088201601 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P02AtanP1 * (q11EdgeS002G029082P02AtanDown ^ 2)) = q11EdgeS002G029082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P02AtanDown ^ 2) 1 q11EdgeS002G029082P02AtanP1 q11EdgeS002G029082P02AtanP2 q11EdgeS002G029082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0e032e97d3fddb7c : q11EdgeS002G029082P02AtanP3 = N3.frac (114254861774938524867221582310861210395210932668220358518849) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G029082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P02AtanP3_exact : (q11EdgeS002G029082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G029082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G029082P02AtanP3 = N3.frac (114254861774938524867221582310861210395210932668220358518849) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_0e032e97d3fddb7c
  have hBridge2 : q11EdgeS002G029082P02AtanP2 = N3.frac (2354596312249875709643924451926088201601) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_710edf2b7fd2d960
  have hBridge3 : q11EdgeS002G029082P02AtanDown = N3.frac (6965930143) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6965930143 : Int) * (6965930143 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48524182757156000449 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanDown) = N3.frac (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P02AtanDown ^ 2) = (q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanDown) := pow_two q11EdgeS002G029082P02AtanDown
  have hBridge10 : (q11EdgeS002G029082P02AtanDown ^ 2) = N3.frac (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2354596312249875709643924451926088201601 : Int) * (48524182757156000449 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (114254861774938524867221582310861210395210932668220358518849 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P02AtanP2 * (q11EdgeS002G029082P02AtanDown ^ 2)) = N3.frac (114254861774938524867221582310861210395210932668220358518849) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (114254861774938524867221582310861210395210932668220358518849 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (114254861774938524867221582310861210395210932668220358518849 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P02AtanP2 * (q11EdgeS002G029082P02AtanDown ^ 2)) = q11EdgeS002G029082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P02AtanDown ^ 2) 2 q11EdgeS002G029082P02AtanP2 q11EdgeS002G029082P02AtanP3 q11EdgeS002G029082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_62e3b60ad21ccbbf : q11EdgeS002G029082P02AtanP4 = N3.frac (5544123793660714192834372565693631991502428300755482695662641849246574418963201) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G029082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P02AtanP4_exact : (q11EdgeS002G029082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G029082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G029082P02AtanP4 = N3.frac (5544123793660714192834372565693631991502428300755482695662641849246574418963201) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_62e3b60ad21ccbbf
  have hBridge2 : q11EdgeS002G029082P02AtanP3 = N3.frac (114254861774938524867221582310861210395210932668220358518849) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_0e032e97d3fddb7c
  have hBridge3 : q11EdgeS002G029082P02AtanDown = N3.frac (6965930143) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6965930143 : Int) * (6965930143 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48524182757156000449 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanDown) = N3.frac (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P02AtanDown ^ 2) = (q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanDown) := pow_two q11EdgeS002G029082P02AtanDown
  have hBridge10 : (q11EdgeS002G029082P02AtanDown ^ 2) = N3.frac (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (114254861774938524867221582310861210395210932668220358518849 : Int) * (48524182757156000449 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (5544123793660714192834372565693631991502428300755482695662641849246574418963201 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P02AtanP3 * (q11EdgeS002G029082P02AtanDown ^ 2)) = N3.frac (5544123793660714192834372565693631991502428300755482695662641849246574418963201) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5544123793660714192834372565693631991502428300755482695662641849246574418963201 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (5544123793660714192834372565693631991502428300755482695662641849246574418963201 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P02AtanP3 * (q11EdgeS002G029082P02AtanDown ^ 2)) = q11EdgeS002G029082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P02AtanDown ^ 2) 3 q11EdgeS002G029082P02AtanP3 q11EdgeS002G029082P02AtanP4 q11EdgeS002G029082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_37a5fe04ab892137 : q11EdgeS002G029082P02AtanP5 = N3.frac (269024076191889539345361488976887621929647190462263146493593206650012322342980107702795330470477249) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G029082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P02AtanP5_exact : (q11EdgeS002G029082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G029082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G029082P02AtanP5 = N3.frac (269024076191889539345361488976887621929647190462263146493593206650012322342980107702795330470477249) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_37a5fe04ab892137
  have hBridge2 : q11EdgeS002G029082P02AtanP4 = N3.frac (5544123793660714192834372565693631991502428300755482695662641849246574418963201) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_62e3b60ad21ccbbf
  have hBridge3 : q11EdgeS002G029082P02AtanDown = N3.frac (6965930143) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6965930143 : Int) * (6965930143 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48524182757156000449 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanDown) = N3.frac (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P02AtanDown ^ 2) = (q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanDown) := pow_two q11EdgeS002G029082P02AtanDown
  have hBridge10 : (q11EdgeS002G029082P02AtanDown ^ 2) = N3.frac (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5544123793660714192834372565693631991502428300755482695662641849246574418963201 : Int) * (48524182757156000449 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (269024076191889539345361488976887621929647190462263146493593206650012322342980107702795330470477249 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P02AtanP4 * (q11EdgeS002G029082P02AtanDown ^ 2)) = N3.frac (269024076191889539345361488976887621929647190462263146493593206650012322342980107702795330470477249) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (269024076191889539345361488976887621929647190462263146493593206650012322342980107702795330470477249 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (269024076191889539345361488976887621929647190462263146493593206650012322342980107702795330470477249 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P02AtanP4 * (q11EdgeS002G029082P02AtanDown ^ 2)) = q11EdgeS002G029082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P02AtanDown ^ 2) 4 q11EdgeS002G029082P02AtanP4 q11EdgeS002G029082P02AtanP5 q11EdgeS002G029082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7ca35f516c4d6916 : q11EdgeS002G029082P02AtanP6 = N3.frac (13054173439210308485028608009640415473913024286166011440404682057508018981533512890327021684315353253595093325088284801) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS002G029082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P02AtanP6_exact : (q11EdgeS002G029082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G029082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G029082P02AtanP6 = N3.frac (13054173439210308485028608009640415473913024286166011440404682057508018981533512890327021684315353253595093325088284801) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_7ca35f516c4d6916
  have hBridge2 : q11EdgeS002G029082P02AtanP5 = N3.frac (269024076191889539345361488976887621929647190462263146493593206650012322342980107702795330470477249) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_37a5fe04ab892137
  have hBridge3 : q11EdgeS002G029082P02AtanDown = N3.frac (6965930143) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6965930143 : Int) * (6965930143 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48524182757156000449 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanDown) = N3.frac (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P02AtanDown ^ 2) = (q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanDown) := pow_two q11EdgeS002G029082P02AtanDown
  have hBridge10 : (q11EdgeS002G029082P02AtanDown ^ 2) = N3.frac (48524182757156000449) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (269024076191889539345361488976887621929647190462263146493593206650012322342980107702795330470477249 : Int) * (48524182757156000449 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (13054173439210308485028608009640415473913024286166011440404682057508018981533512890327021684315353253595093325088284801 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P02AtanP5 * (q11EdgeS002G029082P02AtanDown ^ 2)) = N3.frac (13054173439210308485028608009640415473913024286166011440404682057508018981533512890327021684315353253595093325088284801) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13054173439210308485028608009640415473913024286166011440404682057508018981533512890327021684315353253595093325088284801 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (13054173439210308485028608009640415473913024286166011440404682057508018981533512890327021684315353253595093325088284801 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P02AtanP5 * (q11EdgeS002G029082P02AtanDown ^ 2)) = q11EdgeS002G029082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P02AtanDown ^ 2) 5 q11EdgeS002G029082P02AtanP5 q11EdgeS002G029082P02AtanP6 q11EdgeS002G029082P02AtanP5_exact hBridge19
def q11EdgeS002G029082P02AtanSeries : QI := ⟨((3468190139389969812628777512087106930112267448966608432669228116311994154416316951999443796343803445249529091285251703242266220079072487071122537 : Rat) / (45045 * 2 ^ 468)), ((3468190139421823715031242903731860219695577930176785576040928624216706666505952049938361523463867694840873168669461044519816530980265503075761047 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS002G029082P02AtanShifted : QI := ⟨((3468190139389969812628777512087106930112267448966608432669228116311994154416316951999443796343803445249529091285251703242266220079072487071122537 : Rat) / (45045 * 2 ^ 468)), ((3468190139421823715031242903731860219695577930176785576040928624216706666505952049938361523463867694840873168669461044519816530980265503075761047 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS002G029082P02AtanPositive : QI := ⟨((962421105297111250531619905452334367323789824825788663670855854396202845501567919060977364855244187715107840104075371474328904364789626577463972856787102336517 : Rat) / (859165191650390625 * 2 ^ 468)), ((962421105297718815506864802224753604038025145359959508544561329507971522293706170478244647163134733655682756570345928339017627219330800714481786401891068148219 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS002G029082P02AtanValue : QI := ⟨((1616033355123 : Rat) / 1099511627776), ((1616033355125 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2fbb2a11a4c7b438 : q11EdgeS002G029082P02AtanSeries.lo = N3.frac (3468190139389969812628777512087106930112267448966608432669228116311994154416316951999443796343803445249529091285251703242266220079072487071122537) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G029082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73ad8b495cb647ff : q11EdgeS002G029082P02AtanSeries.hi = N3.frac (3468190139421823715031242903731860219695577930176785576040928624216706666505952049938361523463867694840873168669461044519816530980265503075761047) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G029082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P02AtanSeries_exact : atser q11EdgeS002G029082P02AtanRatio = q11EdgeS002G029082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G029082P02AtanRatio q11EdgeS002G029082P02AtanDown q11EdgeS002G029082P02AtanUp q11EdgeS002G029082P02AtanH0 q11EdgeS002G029082P02AtanP6 q11EdgeS002G029082P02AtanSeries
    q11EdgeS002G029082P02AtanDown_exact q11EdgeS002G029082P02AtanUp_exact q11EdgeS002G029082P02AtanH0_exact q11EdgeS002G029082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P02AtanDown = N3.frac (6965930143) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G029082P02AtanUp = N3.frac (111454882289) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G029082P02AtanH0 = N3.frac (8109997944667035497509973840922790697328412814069414295682091836839183096939379936384386334487849679654498190213) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_114f1c409df28f8b
  have hBridge7 : q11EdgeS002G029082P02AtanP6 = N3.frac (13054173439210308485028608009640415473913024286166011440404682057508018981533512890327021684315353253595093325088284801) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_7ca35f516c4d6916
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (6965930143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6965930143 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G029082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (6965930143 : Int) * (8109997944667035497509973840922790697328412814069414295682091836839183096939379936384386334487849679654498190213 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (56493679142424148670555728221625554654199980391873587536646998271532303378466117742589419201966192550758162768743684290459 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanH0) = N3.frac (56493679142424148670555728221625554654199980391873587536646998271532303378466117742589419201966192550758162768743684290459) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6965930143 : Int) * (13054173439210308485028608009640415473913024286166011440404682057508018981533512890327021684315353253595093325088284801 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (90934460252145065992189444751685404740774366035294876994797822862726368887680457807408053478186949546911183710130581231454656543 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanP6) = N3.frac (90934460252145065992189444751685404740774366035294876994797822862726368887680457807408053478186949546911183710130581231454656543) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (90934460252145065992189444751685404740774366035294876994797822862726368887680457807408053478186949546911183710130581231454656543 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (90934460252145065992189444751685404740774366035294876994797822862726368887680457807408053478186949546911183710130581231454656543 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanP6) / (13 : Rat)) = N3.frac (90934460252145065992189444751685404740774366035294876994797822862726368887680457807408053478186949546911183710130581231454656543) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((56493679142424148670555728221625554654199980391873587536646998271532303378466117742589419201966192550758162768743684290459 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (90934460252145065992189444751685404740774366035294876994797822862726368887680457807408053478186949546911183710130581231454656543 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3468190139389969812628777512087106930112267448966608432669228116311994154416316951999443796343803445249529091285251703242266220079072487071122537 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanH0) - ((q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanP6) / (13 : Rat))) = N3.frac (3468190139389969812628777512087106930112267448966608432669228116311994154416316951999443796343803445249529091285251703242266220079072487071122537) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((56493679142424148670555728221625554654199980391873587536646998271532303378466117742589419201966192550758162768743684290459 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (90934460252145065992189444751685404740774366035294876994797822862726368887680457807408053478186949546911183710130581231454656543 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3468190139390599988438324877394432802964396628821461999025852709809568103328755645735835421916408783060132926845611797745377425007006467840965527 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanH0) + ((q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanP6) / (13 : Rat))) = N3.frac (3468190139390599988438324877394432802964396628821461999025852709809568103328755645735835421916408783060132926845611797745377425007006467840965527) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((111454882289 : Int) * 68719476736 - (6965930143 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS002G029082P02AtanUp - q11EdgeS002G029082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3468190139390599988438324877394432802964396628821461999025852709809568103328755645735835421916408783060132926845611797745377425007006467840965527 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3468190139421823715031242903731860219695577930176785576040928624216706666505952049938361523463867694840873168669461044519816530980265503075761047 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanH0) + ((q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G029082P02AtanUp - q11EdgeS002G029082P02AtanDown)) = N3.frac (3468190139421823715031242903731860219695577930176785576040928624216706666505952049938361523463867694840873168669461044519816530980265503075761047) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G029082P02AtanSeries.lo = N3.frac (3468190139389969812628777512087106930112267448966608432669228116311994154416316951999443796343803445249529091285251703242266220079072487071122537) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2fbb2a11a4c7b438
  have hBridge52 : q11EdgeS002G029082P02AtanSeries.hi = N3.frac (3468190139421823715031242903731860219695577930176785576040928624216706666505952049938361523463867694840873168669461044519816530980265503075761047) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_73ad8b495cb647ff
  have hInt53 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3468190139389969812628777512087106930112267448966608432669228116311994154416316951999443796343803445249529091285251703242266220079072487071122537 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (3468190139389969812628777512087106930112267448966608432669228116311994154416316951999443796343803445249529091285251703242266220079072487071122537 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanH0) - ((q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanP6) / (13 : Rat))) = q11EdgeS002G029082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3468190139421823715031242903731860219695577930176785576040928624216706666505952049938361523463867694840873168669461044519816530980265503075761047 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (3468190139421823715031242903731860219695577930176785576040928624216706666505952049938361523463867694840873168669461044519816530980265503075761047 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanH0) + ((q11EdgeS002G029082P02AtanDown * q11EdgeS002G029082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G029082P02AtanUp - q11EdgeS002G029082P02AtanDown)) = q11EdgeS002G029082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5b8817a8ee85e46e : q11EdgeS002G029082P02AtanShifted.lo = N3.frac (3468190139389969812628777512087106930112267448966608432669228116311994154416316951999443796343803445249529091285251703242266220079072487071122537) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G029082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fb4d26f7e5322ae6 : q11EdgeS002G029082P02AtanShifted.hi = N3.frac (3468190139421823715031242903731860219695577930176785576040928624216706666505952049938361523463867694840873168669461044519816530980265503075761047) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G029082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P02AtanShifted_exact : atanS q11EdgeS002G029082P02AtanReduced = q11EdgeS002G029082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G029082P02AtanReduced q11EdgeS002G029082P02AtanRatio q11EdgeS002G029082P02AtanIndex q11EdgeS002G029082P02AtanSeries q11EdgeS002G029082P02AtanShifted
    q11EdgeS002G029082P02AtanIndex_exact q11EdgeS002G029082P02AtanRatio_exact q11EdgeS002G029082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P02AtanSeries.lo = N3.frac (3468190139389969812628777512087106930112267448966608432669228116311994154416316951999443796343803445249529091285251703242266220079072487071122537) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2fbb2a11a4c7b438
  have hBridge5 : q11EdgeS002G029082P02AtanSeries.hi = N3.frac (3468190139421823715031242903731860219695577930176785576040928624216706666505952049938361523463867694840873168669461044519816530980265503075761047) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_73ad8b495cb647ff
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (3468190139389969812628777512087106930112267448966608432669228116311994154416316951999443796343803445249529091285251703242266220079072487071122537 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3468190139389969812628777512087106930112267448966608432669228116311994154416316951999443796343803445249529091285251703242266220079072487071122537 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G029082P02AtanSeries.lo) = N3.frac (3468190139389969812628777512087106930112267448966608432669228116311994154416316951999443796343803445249529091285251703242266220079072487071122537) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (3468190139421823715031242903731860219695577930176785576040928624216706666505952049938361523463867694840873168669461044519816530980265503075761047 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3468190139421823715031242903731860219695577930176785576040928624216706666505952049938361523463867694840873168669461044519816530980265503075761047 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G029082P02AtanSeries.hi) = N3.frac (3468190139421823715031242903731860219695577930176785576040928624216706666505952049938361523463867694840873168669461044519816530980265503075761047) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G029082P02AtanShifted.lo = N3.frac (3468190139389969812628777512087106930112267448966608432669228116311994154416316951999443796343803445249529091285251703242266220079072487071122537) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5b8817a8ee85e46e
  have hBridge17 : q11EdgeS002G029082P02AtanShifted.hi = N3.frac (3468190139421823715031242903731860219695577930176785576040928624216706666505952049938361523463867694840873168669461044519816530980265503075761047) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fb4d26f7e5322ae6
  have hInt18 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3468190139389969812628777512087106930112267448966608432669228116311994154416316951999443796343803445249529091285251703242266220079072487071122537 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (3468190139389969812628777512087106930112267448966608432669228116311994154416316951999443796343803445249529091285251703242266220079072487071122537 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G029082P02AtanSeries.lo) = q11EdgeS002G029082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3468190139421823715031242903731860219695577930176785576040928624216706666505952049938361523463867694840873168669461044519816530980265503075761047 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (3468190139421823715031242903731860219695577930176785576040928624216706666505952049938361523463867694840873168669461044519816530980265503075761047 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G029082P02AtanSeries.hi) = q11EdgeS002G029082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G029082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_91b544029d79cf98 : q11EdgeS002G029082P02AtanPositive.lo = N3.frac (962421105297111250531619905452334367323789824825788663670855854396202845501567919060977364855244187715107840104075371474328904364789626577463972856787102336517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G029082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d65600e3d386df0b : q11EdgeS002G029082P02AtanPositive.hi = N3.frac (962421105297718815506864802224753604038025145359959508544561329507971522293706170478244647163134733655682756570345928339017627219330800714481786401891068148219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G029082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P02AtanPositive_exact : atanP q11EdgeS002G029082P02AtanMagnitude = q11EdgeS002G029082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G029082P02AtanMagnitude q11EdgeS002G029082P02AtanReduced q11EdgeS002G029082P02AtanShifted q11EdgeS002G029082P02AtanPositive
    q11EdgeS002G029082P02AtanReduced_exact q11EdgeS002G029082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P02AtanMagnitude = N3.frac (37144377453240718661) (3765237321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt7 : (1 : Int) * 3765237321875000000 < (37144377453240718661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33379140131365718660 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G029082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G029082P02AtanShifted.lo = N3.frac (3468190139389969812628777512087106930112267448966608432669228116311994154416316951999443796343803445249529091285251703242266220079072487071122537) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5b8817a8ee85e46e
  have hBridge24 : q11EdgeS002G029082P02AtanShifted.hi = N3.frac (3468190139421823715031242903731860219695577930176785576040928624216706666505952049938361523463867694840873168669461044519816530980265503075761047) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fb4d26f7e5322ae6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (3468190139421823715031242903731860219695577930176785576040928624216706666505952049938361523463867694840873168669461044519816530980265503075761047 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (962421105297111250531619905452334367323789824825788663670855854396202845501567919060977364855244187715107840104075371474328904364789626577463972856787102336517 : Int) * 100000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082P02AtanShifted.hi) = N3.frac (962421105297111250531619905452334367323789824825788663670855854396202845501567919060977364855244187715107840104075371474328904364789626577463972856787102336517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (3468190139389969812628777512087106930112267448966608432669228116311994154416316951999443796343803445249529091285251703242266220079072487071122537 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (962421105297718815506864802224753604038025145359959508544561329507971522293706170478244647163134733655682756570345928339017627219330800714481786401891068148219 : Int) * 200000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082P02AtanShifted.lo) = N3.frac (962421105297718815506864802224753604038025145359959508544561329507971522293706170478244647163134733655682756570345928339017627219330800714481786401891068148219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G029082P02AtanPositive.lo = N3.frac (962421105297111250531619905452334367323789824825788663670855854396202845501567919060977364855244187715107840104075371474328904364789626577463972856787102336517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_91b544029d79cf98
  have hBridge46 : q11EdgeS002G029082P02AtanPositive.hi = N3.frac (962421105297718815506864802224753604038025145359959508544561329507971522293706170478244647163134733655682756570345928339017627219330800714481786401891068148219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d65600e3d386df0b
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (962421105297111250531619905452334367323789824825788663670855854396202845501567919060977364855244187715107840104075371474328904364789626577463972856787102336517 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (962421105297111250531619905452334367323789824825788663670855854396202845501567919060977364855244187715107840104075371474328904364789626577463972856787102336517 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082P02AtanShifted.hi) = q11EdgeS002G029082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (962421105297718815506864802224753604038025145359959508544561329507971522293706170478244647163134733655682756570345928339017627219330800714481786401891068148219 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (962421105297718815506864802224753604038025145359959508544561329507971522293706170478244647163134733655682756570345928339017627219330800714481786401891068148219 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082P02AtanShifted.lo) = q11EdgeS002G029082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G029082P02AtanValue_exact : atanI q11EdgeS002G029082P02AtanArgument = q11EdgeS002G029082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G029082P02AtanArgument q11EdgeS002G029082P02AtanMagnitude q11EdgeS002G029082P02AtanPositive q11EdgeS002G029082P02AtanValue
    q11EdgeS002G029082P02AtanMagnitude_exact q11EdgeS002G029082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P02AtanArgument = N3.frac (37144377453240718661) (3765237321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt7 : (0 : Int) * 3765237321875000000 ≤ (37144377453240718661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37144377453240718661 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G029082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082P02AtanPositive.lo = N3.frac (962421105297111250531619905452334367323789824825788663670855854396202845501567919060977364855244187715107840104075371474328904364789626577463972856787102336517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_91b544029d79cf98
  have hBridge10 : q11EdgeS002G029082P02AtanPositive.hi = N3.frac (962421105297718815506864802224753604038025145359959508544561329507971522293706170478244647163134733655682756570345928339017627219330800714481786401891068148219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d65600e3d386df0b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1616033355123 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (962421105297111250531619905452334367323789824825788663670855854396202845501567919060977364855244187715107840104075371474328904364789626577463972856787102336517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 97111116707762125442368711700871944024740131268444726554670359497220589202810266064056572767190988521898005620509521215574307348816700142667819506099596296192 rfl
  have hInt13 : (962421105297111250531619905452334367323789824825788663670855854396202845501567919060977364855244187715107840104075371474328904364789626577463972856787102336517 : Int) * 1099511627776 < ((1616033355123 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 557697890010150122253517106825431340974455370574760113952924160944617345458549923060508944820838607691792950094575678484747015258402243447732180493900403703807 rfl
  have hBridge14 : (rdn q11EdgeS002G029082P02AtanPositive.lo) = N3.frac (1616033355123) 1099511627776 := root129_rdn_cert (1616033355123 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1616033355125 : Int)-1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) < (962421105297718815506864802224753604038025145359959508544561329507971522293706170478244647163134733655682756570345928339017627219330800714481786401891068148219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 110326864901051472226246474338907690664848106994331966991309193148945469975338640955951231141996761412572828221292962862352633748325985837990464283618725330943 rfl
  have hInt17 : (962421105297718815506864802224753604038025145359959508544561329507971522293706170478244647163134733655682756570345928339017627219330800714481786401891068148219 : Int) * 1099511627776 ≤ (1616033355125 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 544482141816860775469639344187395594334347394848872873516285327292892464686021548168614286446032834801118127493792236837968688858892957752409535716381274669056 rfl
  have hBridge18 : (rup q11EdgeS002G029082P02AtanPositive.hi) = N3.frac (1616033355125) 1099511627776 := root129_rup_cert (1616033355125 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G029082P02AtanValue.lo = N3.frac (1616033355123) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G029082P02AtanValue.hi = N3.frac (1616033355125) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1616033355123 : Int) * 1099511627776 = (1616033355123 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G029082P02AtanPositive.lo) = q11EdgeS002G029082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1616033355125 : Int) * 1099511627776 = (1616033355125 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G029082P02AtanPositive.hi) = q11EdgeS002G029082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G029082P02 : EV := ⟨⟨((-218187015329 : Rat) / 549755813888), ((-218187015327 : Rat) / 549755813888)⟩, ⟨((1409235880887 : Rat) / 2199023255552), ((1409235880889 : Rat) / 2199023255552)⟩, ⟨((1616033355123 : Rat) / 1099511627776), ((1616033355125 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G029082P02AtU_exact : edge q11EdgeS002G029082P02U q11EdgeS002G029082Y = q11EdgeS002G029082P02 := by
  refine q11Edge082_exact q11EdgeS002G029082P02U q11EdgeS002G029082Y q11EdgeS002G029082P02LogArgument q11EdgeS002G029082P02AtanArgument q11EdgeS002G029082P02LogValue q11EdgeS002G029082P02AtanValue q11EdgeS002G029082P02
    q11EdgeS002G029082P02LogArgument_exact q11EdgeS002G029082P02AtanArgument_exact q11EdgeS002G029082P02LogValue_exact q11EdgeS002G029082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P02U = N3.frac (37144377453240718661) (19669665174960445000) := rfl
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
  have hInt18 : (0 : Int) * 19669665174960445000 ≤ (37144377453240718661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37144377453240718661 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G029082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3933933034992089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3933933034992088 rfl
  have hInt22 : (0 : Int) * 3933933034992089 ≤ (753047464375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 753047464375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G029082P02LogValue.lo = N3.frac (1409235880887) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G029082P02LogValue.hi = N3.frac (1409235880889) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1409235880887 : Int) * (2199023255552 : Int) = (1409235880887 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P02LogValue.lo) = N3.frac (1409235880887) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1409235880889 : Int) * (2199023255552 : Int) = (1409235880889 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P02LogValue.hi) = N3.frac (1409235880889) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G029082P02AtanValue.lo = N3.frac (1616033355123) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G029082P02AtanValue.hi = N3.frac (1616033355125) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1409235880887 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-789787374665 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P02LogValue.lo) - (1 : Rat)) = N3.frac (-789787374665) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (8650810229731863487345328128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (37144377453240718661 : Int) * (-789787374665 : Int) * (8650810229731863487345328128000 : Int) = (-5867232070472161197509812824713 : Int) * 19669665174960445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P02LogValue.lo) - (1 : Rat))) = N3.frac (-5867232070472161197509812824713) (8650810229731863487345328128000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (540675639358241467959083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (753047464375000 : Int) * (1616033355123 : Int) * (540675639358241467959083008 : Int) = (152118727552599883280390625 : Int) * 3933933034992089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G029082Y * q11EdgeS002G029082P02AtanValue.lo) = N3.frac (152118727552599883280390625) (540675639358241467959083008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8650810229731863487345328128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (540675639358241467959083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (8650810229731863487345328128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5867232070472161197509812824713 : Int) * 540675639358241467959083008 + (152118727552599883280390625 : Int) * 8650810229731863487345328128000) * (8650810229731863487345328128000 : Int) = (-3433332429630563065023562824713 : Int) * 8650810229731863487345328128000 * 540675639358241467959083008 := rfl
  have hBridge57 : ((q11EdgeS002G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P02AtanValue.lo)) = N3.frac (-3433332429630563065023562824713) (8650810229731863487345328128000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1409235880889 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-789787374663 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P02LogValue.hi) - (1 : Rat)) = N3.frac (-789787374663) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43254051148659317436726640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (37144377453240718661 : Int) * (-789787374663 : Int) * (43254051148659317436726640640000 : Int) = (-29336160352286517232642582686243 : Int) * 19669665174960445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P02LogValue.hi) - (1 : Rat))) = N3.frac (-29336160352286517232642582686243) (43254051148659317436726640640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (540675639358241467959083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (753047464375000 : Int) * (1616033355125 : Int) * (540675639358241467959083008 : Int) = (152118727552788145146484375 : Int) * 3933933034992089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G029082Y * q11EdgeS002G029082P02AtanValue.hi) = N3.frac (152118727552788145146484375) (540675639358241467959083008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43254051148659317436726640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (540675639358241467959083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43254051148659317436726640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-29336160352286517232642582686243 : Int) * 540675639358241467959083008 + (152118727552788145146484375 : Int) * 43254051148659317436726640640000) * (43254051148659317436726640640000 : Int) = (-17166662148063465620923832686243 : Int) * 43254051148659317436726640640000 * 540675639358241467959083008 := rfl
  have hBridge77 : ((q11EdgeS002G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P02AtanValue.hi)) = N3.frac (-17166662148063465620923832686243) (43254051148659317436726640640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8650810229731863487345328128000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-436374030658 : Int) * 8650810229731863487345328128000 ≤ (-3433332429630563065023562824713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6322850602819718365750558195712 rfl
  have hInt80 : (-3433332429630563065023562824713 : Int) * 1099511627776 < ((-436374030658 : Int)+1) * 8650810229731863487345328128000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2327959626912145121594769932287 rfl
  have hBridge81 : (rdn ((q11EdgeS002G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P02AtanValue.lo))) = N3.frac (-436374030658) 1099511627776 := root129_rdn_cert (-436374030658 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43254051148659317436726640640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-436374030654 : Int)-1) * 43254051148659317436726640640000 < (-17166662148063465620923832686243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93138267749263730813207314431 rfl
  have hInt84 : (-17166662148063465620923832686243 : Int) * 1099511627776 ≤ (-436374030654 : Int) * 43254051148659317436726640640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43160912880910053705913433325568 rfl
  have hBridge85 : (rup ((q11EdgeS002G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P02AtanValue.hi))) = N3.frac (-436374030654) 1099511627776 := root129_rup_cert (-436374030654 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G029082P02.g.lo = N3.frac (-218187015329) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-436374030658 : Int) * 549755813888 = (-218187015329 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P02AtanValue.lo))) = q11EdgeS002G029082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G029082P02.g.hi = N3.frac (-218187015327) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-436374030654 : Int) * 549755813888 = (-218187015327 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P02AtanValue.hi))) = q11EdgeS002G029082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G029082P02.l.lo = N3.frac (1409235880887) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1409235880887 : Int) * 2199023255552 = (1409235880887 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P02LogValue.lo) = q11EdgeS002G029082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G029082P02.l.hi = N3.frac (1409235880889) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1409235880889 : Int) * 2199023255552 = (1409235880889 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P02LogValue.hi) = q11EdgeS002G029082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G029082P02.a.lo = N3.frac (1616033355123) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1616033355123 : Int) * 1099511627776 = (1616033355123 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G029082P02AtanValue.lo = q11EdgeS002G029082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G029082P02.a.hi = N3.frac (1616033355125) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1616033355125 : Int) * 1099511627776 = (1616033355125 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G029082P02AtanValue.hi = q11EdgeS002G029082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G029082P02_exact : edge (q11EdgeS002G029082X - pinnedEdge 2) q11EdgeS002G029082Y = q11EdgeS002G029082P02 := by
  rw [q11EdgeS002G029082P02U_exact]
  exact q11EdgeS002G029082P02AtU_exact

end Li2Lean.P0.Q11Data
end
