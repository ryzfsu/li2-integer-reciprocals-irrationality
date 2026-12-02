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
def q11EdgeS002G029082E0U : Rat := ((46979210040720941161 : Rat) / 19669665174960445000)
def q11EdgeS002G029082E0LogArgument : Rat := ((2221223188140215716412236294037624027921 : Rat) / 386895728095051713413007314598025000000)
def q11EdgeS002G029082E0AtanArgument : Rat := ((46979210040720941161 : Rat) / 3765237321875000000)
theorem q11EdgeS002G029082E0U_exact : q11EdgeS002G029082X = q11EdgeS002G029082E0U := by
  have hBridge1 : q11EdgeS002G029082X = N3.frac (46979210040720941161) (19669665174960445000) := rfl
  have hBridge2 : q11EdgeS002G029082E0U = N3.frac (46979210040720941161) (19669665174960445000) := rfl
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46979210040720941161 : Int) * 19669665174960445000 = (46979210040720941161 : Int) * 19669665174960445000 := rfl
  have hBridge6 : q11EdgeS002G029082X = q11EdgeS002G029082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G029082E0LogArgument_exact : q11EdgeS002G029082E0U ^ 2 + q11EdgeS002G029082Y ^ 2 = q11EdgeS002G029082E0LogArgument := by
  have hBridge1 : q11EdgeS002G029082E0U = N3.frac (46979210040720941161) (19669665174960445000) := rfl
  have hInt2 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46979210040720941161 : Int) * (46979210040720941161 : Int) * (386895728095051713413007314598025000000 : Int) = (2207046176050175294058720669037624027921 : Int) * 19669665174960445000 * 19669665174960445000 := rfl
  have hBridge6 : (q11EdgeS002G029082E0U * q11EdgeS002G029082E0U) = N3.frac (2207046176050175294058720669037624027921) (386895728095051713413007314598025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082E0U ^ 2) = (q11EdgeS002G029082E0U * q11EdgeS002G029082E0U) := pow_two q11EdgeS002G029082E0U
  have hBridge8 : (q11EdgeS002G029082E0U ^ 2) = N3.frac (2207046176050175294058720669037624027921) (386895728095051713413007314598025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2207046176050175294058720669037624027921 : Int) * 15475829123802068536520292583921 + (567080483601616894140625000000 : Int) * 386895728095051713413007314598025000000) * (386895728095051713413007314598025000000 : Int) = (2221223188140215716412236294037624027921 : Int) * 386895728095051713413007314598025000000 * 15475829123802068536520292583921 := rfl
  have hBridge21 : ((q11EdgeS002G029082E0U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = N3.frac (2221223188140215716412236294037624027921) (386895728095051713413007314598025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G029082E0LogArgument = N3.frac (2221223188140215716412236294037624027921) (386895728095051713413007314598025000000) := rfl
  have hInt23 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2221223188140215716412236294037624027921 : Int) * 386895728095051713413007314598025000000 = (2221223188140215716412236294037624027921 : Int) * 386895728095051713413007314598025000000 := rfl
  have hBridge26 : ((q11EdgeS002G029082E0U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = q11EdgeS002G029082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G029082E0AtanArgument_exact : q11EdgeS002G029082E0U / q11EdgeS002G029082Y = q11EdgeS002G029082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G029082E0U = N3.frac (46979210040720941161) (19669665174960445000) := rfl
  have hBridge2 : q11EdgeS002G029082Y = N3.frac (753047464375000) (3933933034992089) := rfl
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (753047464375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46979210040720941161 : Int) * 3933933034992089 * (3765237321875000000 : Int) = (46979210040720941161 : Int) * 19669665174960445000 * (753047464375000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G029082E0U / q11EdgeS002G029082Y) = N3.frac (46979210040720941161) (3765237321875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G029082E0AtanArgument = N3.frac (46979210040720941161) (3765237321875000000) := rfl
  have hInt10 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (46979210040720941161 : Int) * 3765237321875000000 = (46979210040720941161 : Int) * 3765237321875000000 := rfl
  have hBridge13 : (q11EdgeS002G029082E0U / q11EdgeS002G029082Y) = q11EdgeS002G029082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G029082E0LogK : Int := 3
def q11EdgeS002G029082E0LogDown : Rat := ((789056503437 : Rat) / 1099511627776)
def q11EdgeS002G029082E0LogUp : Rat := ((394528251719 : Rat) / 549755813888)
def q11EdgeS002G029082E0LogY : Rat := ((-310455124339 : Rat) / 1888568131213)
theorem q11EdgeS002G029082E0LogK_exact : logRed q11EdgeS002G029082E0LogArgument = q11EdgeS002G029082E0LogK := by
  have hBridge1 : q11EdgeS002G029082E0LogArgument = N3.frac (2221223188140215716412236294037624027921) (386895728095051713413007314598025000000) := rfl
  have hInt2 : (386895728095051713413007314598025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-192883285264630004991447645807998829519 : Int) * 2221223188140215716412236294037624027921 + (1107370267291249879260057111787552373287 : Int) * 386895728095051713413007314598025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G029082E0LogArgument.num = (2221223188140215716412236294037624027921 : Int) ∧ q11EdgeS002G029082E0LogArgument.den = (386895728095051713413007314598025000000 : Nat) := N3.canonical hInt2 (-192883285264630004991447645807998829519) (1107370267291249879260057111787552373287) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2221223188140215716412236294037624027921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2221223188140215716412236294037624027921 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2221223188140215716412236294037624027921 = 130 := N3.log2 hInt5 hInt6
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
  have hInt21 : (2221223188140215716412236294037624027921 : Int) * 1 * (1547582912380206853652029258392100000000 : Int) = (2221223188140215716412236294037624027921 : Int) * 386895728095051713413007314598025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G029082E0LogArgument / pow2z (2 : Int)) = N3.frac (2221223188140215716412236294037624027921) (1547582912380206853652029258392100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1547582912380206853652029258392100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1547582912380206853652029258392099999999 rfl
  have hInt41 : (4 : Int) * 1547582912380206853652029258392100000000 < (2221223188140215716412236294037624027921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 473337914899819734628591848544472083762 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G029082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (130 : Int) - 128 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G029082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G029082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2221223188140215716412236294037624027921 : Int) - (Nat.log2 386895728095051713413007314598025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G029082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G029082E0LogDown_exact : rdn (q11EdgeS002G029082E0LogArgument / pow2z q11EdgeS002G029082E0LogK) = q11EdgeS002G029082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G029082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G029082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G029082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082E0LogArgument = N3.frac (2221223188140215716412236294037624027921) (386895728095051713413007314598025000000) := rfl
  have hInt10 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3095165824760413707304058516784200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2221223188140215716412236294037624027921 : Int) * 1 * (3095165824760413707304058516784200000000 : Int) = (2221223188140215716412236294037624027921 : Int) * 386895728095051713413007314598025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082E0LogArgument / pow2z q11EdgeS002G029082E0LogK) = N3.frac (2221223188140215716412236294037624027921) (3095165824760413707304058516784200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3095165824760413707304058516784200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (789056503437 : Int) * 3095165824760413707304058516784200000000 ≤ (2221223188140215716412236294037624027921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2694562341289165248672528839612983133696 rfl
  have hInt18 : (2221223188140215716412236294037624027921 : Int) * 1099511627776 < ((789056503437 : Int)+1) * 3095165824760413707304058516784200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400603483471248458631529677171216866303 rfl
  have hBridge19 : (rdn (q11EdgeS002G029082E0LogArgument / pow2z q11EdgeS002G029082E0LogK)) = N3.frac (789056503437) 1099511627776 := root129_rdn_cert (789056503437 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G029082E0LogDown = N3.frac (789056503437) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (789056503437 : Int) * 1099511627776 = (789056503437 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G029082E0LogArgument / pow2z q11EdgeS002G029082E0LogK)) = q11EdgeS002G029082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G029082E0LogUp_exact : rup (q11EdgeS002G029082E0LogArgument / pow2z q11EdgeS002G029082E0LogK) = q11EdgeS002G029082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G029082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G029082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G029082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082E0LogArgument = N3.frac (2221223188140215716412236294037624027921) (386895728095051713413007314598025000000) := rfl
  have hInt10 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3095165824760413707304058516784200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2221223188140215716412236294037624027921 : Int) * 1 * (3095165824760413707304058516784200000000 : Int) = (2221223188140215716412236294037624027921 : Int) * 386895728095051713413007314598025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082E0LogArgument / pow2z q11EdgeS002G029082E0LogK) = N3.frac (2221223188140215716412236294037624027921) (3095165824760413707304058516784200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3095165824760413707304058516784200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((789056503438 : Int)-1) * 3095165824760413707304058516784200000000 < (2221223188140215716412236294037624027921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2694562341289165248672528839612983133695 rfl
  have hInt18 : (2221223188140215716412236294037624027921 : Int) * 1099511627776 ≤ (789056503438 : Int) * 3095165824760413707304058516784200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 400603483471248458631529677171216866304 rfl
  have hBridge19 : (rup (q11EdgeS002G029082E0LogArgument / pow2z q11EdgeS002G029082E0LogK)) = N3.frac (789056503438) 1099511627776 := root129_rup_cert (789056503438 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G029082E0LogUp = N3.frac (394528251719) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (789056503438 : Int) * 549755813888 = (394528251719 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G029082E0LogArgument / pow2z q11EdgeS002G029082E0LogK)) = q11EdgeS002G029082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G029082E0LogY_exact : logCoordinate q11EdgeS002G029082E0LogDown = q11EdgeS002G029082E0LogY := by
  have hBridge1 : q11EdgeS002G029082E0LogDown = N3.frac (789056503437) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((789056503437 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-310455124339 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G029082E0LogDown - (1 : Rat)) = N3.frac (-310455124339) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((789056503437 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1888568131213 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G029082E0LogDown + (1 : Rat)) = N3.frac (1888568131213) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-310455124339 : Int) * 1099511627776 * (1888568131213 : Int) = (-310455124339 : Int) * 1099511627776 * (1888568131213 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G029082E0LogDown - (1 : Rat)) / (q11EdgeS002G029082E0LogDown + (1 : Rat))) = N3.frac (-310455124339) (1888568131213) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G029082E0LogDown = ((q11EdgeS002G029082E0LogDown - (1 : Rat)) / (q11EdgeS002G029082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G029082E0LogDown = N3.frac (-310455124339) (1888568131213) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G029082E0LogY = N3.frac (-310455124339) (1888568131213) := rfl
  have hInt23 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-310455124339 : Int) * 1888568131213 = (-310455124339 : Int) * 1888568131213 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G029082E0LogDown = q11EdgeS002G029082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G029082E0LogH0 : Rat := ((2018312264242042280290649053606491406766817731617000219728680135751588465873668022475957554126374633659284233132952765300329932 : Rat) / 1999999134458167572338239234605360243057423284005217428910702832291122827005342507289333891844993403153332062483500118354096785)
def q11EdgeS002G029082E0LogH1 : Rat := ((190004946759650890708985983811754433558813141028695559225127539751623850285106471742808754698602480707 : Rat) / 560743817510142753756972857610578833445058807127268721545804642008576747982382655772163830248896836265)
def q11EdgeS002G029082E0LogH2 : Rat := ((32063337586826761785731467947828172696689899174441863483693164150050100130912 : Rat) / 157216882476818413361576772344686661729868669083929661188137916668242277757185)
def q11EdgeS002G029082E0LogH3 : Rat := ((1286461413932862893936521572391558814789485143590495 : Rat) / 8815843300950044998520666342016996457020376473693573)
def q11EdgeS002G029082E0LogH4 : Rat := ((40101026906622090585047348 : Rat) / 353102269037102955300285531)
def q11EdgeS002G029082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082E0LogP1 : Rat := ((96382384228343950186921 : Rat) / 3566689586233363184851369)
def q11EdgeS002G029082E0LogP2 : Rat := ((9289563989540124634126342786295058990839460241 : Rat) / 12721274604545519478384799916330442217922621174161)
def q11EdgeS002G029082E0LogP3 : Rat := ((895350325753644012779990007881863860569891094709149432924594697707961 : Rat) / 45372837655647449743600800099476670051910149807771907990804593555048276409)
def q11EdgeS002G029082E0LogP4 : Rat := ((86295999115760636822795483468063121118294141876501667274816425167243543534413926676219778081 : Rat) / 161830827564254762989025355731768783101027072764002517040636260319935569403285037740884222294053921)
def q11EdgeS002G029082E0LogP5 : Rat := ((8317414144144071473759039758434176208672921898104992552415052400791417630698362647186625672652305887384637088678601 : Rat) / 577200327404954566331382174489281455427827787591693341676970514369732417606159453763155524341989438139489772722510856667849)
def q11EdgeS002G029082E0LogP6 : Rat := ((801652205827156449121715712106684480662396769955838159860150456127918735530009214534035835584651982162972607873167845085979782066842777521 : Rat) / 2058694396925739163237760147253814343240001349428269700006998075491078074800111193241531065955752354572629503505003915706496439620082218601665935281)
theorem q11EdgeS002G029082E0LogH6_exact : hsum (q11EdgeS002G029082E0LogY ^ 2) 6 0 = q11EdgeS002G029082E0LogH6 := by
  have hBridge1 : q11EdgeS002G029082E0LogY = N3.frac (-310455124339) (1888568131213) := rfl
  have hInt2 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310455124339 : Int) * (-310455124339 : Int) * (3566689586233363184851369 : Int) = (96382384228343950186921 : Int) * 1888568131213 * 1888568131213 := rfl
  have hBridge6 : (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogY) = N3.frac (96382384228343950186921) (3566689586233363184851369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082E0LogY ^ 2) = (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogY) := pow_two q11EdgeS002G029082E0LogY
  have hBridge8 : (q11EdgeS002G029082E0LogY ^ 2) = N3.frac (96382384228343950186921) (3566689586233363184851369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G029082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G029082E0LogH5_exact : hsum (q11EdgeS002G029082E0LogY ^ 2) 5 1 = q11EdgeS002G029082E0LogH5 := by
  have hBridge1 : q11EdgeS002G029082E0LogY = N3.frac (-310455124339) (1888568131213) := rfl
  have hInt2 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310455124339 : Int) * (-310455124339 : Int) * (3566689586233363184851369 : Int) = (96382384228343950186921 : Int) * 1888568131213 * 1888568131213 := rfl
  have hBridge6 : (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogY) = N3.frac (96382384228343950186921) (3566689586233363184851369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082E0LogY ^ 2) = (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogY) := pow_two q11EdgeS002G029082E0LogY
  have hBridge8 : (q11EdgeS002G029082E0LogY ^ 2) = N3.frac (96382384228343950186921) (3566689586233363184851369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96382384228343950186921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3566689586233363184851369 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G029082E0LogY ^ 2) * q11EdgeS002G029082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082E0LogY ^ 2) * q11EdgeS002G029082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082E0LogY ^ 2) * q11EdgeS002G029082E0LogH6)) = q11EdgeS002G029082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082E0LogY ^ 2) 5 0 q11EdgeS002G029082E0LogH6 q11EdgeS002G029082E0LogH5 q11EdgeS002G029082E0LogH6_exact hBridge32
theorem q11EdgeS002G029082E0LogH4_exact : hsum (q11EdgeS002G029082E0LogY ^ 2) 4 2 = q11EdgeS002G029082E0LogH4 := by
  have hBridge1 : q11EdgeS002G029082E0LogY = N3.frac (-310455124339) (1888568131213) := rfl
  have hInt2 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310455124339 : Int) * (-310455124339 : Int) * (3566689586233363184851369 : Int) = (96382384228343950186921 : Int) * 1888568131213 * 1888568131213 := rfl
  have hBridge6 : (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogY) = N3.frac (96382384228343950186921) (3566689586233363184851369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082E0LogY ^ 2) = (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogY) := pow_two q11EdgeS002G029082E0LogY
  have hBridge8 : (q11EdgeS002G029082E0LogY ^ 2) = N3.frac (96382384228343950186921) (3566689586233363184851369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082E0LogH4 = N3.frac (40101026906622090585047348) (353102269037102955300285531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39233585448566995033365059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96382384228343950186921 : Int) * (1 : Int) * (39233585448566995033365059 : Int) = (96382384228343950186921 : Int) * 3566689586233363184851369 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G029082E0LogY ^ 2) * q11EdgeS002G029082E0LogH5) = N3.frac (96382384228343950186921) (39233585448566995033365059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39233585448566995033365059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (353102269037102955300285531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39233585448566995033365059 + (96382384228343950186921 : Int) * 9) * (353102269037102955300285531 : Int) = (40101026906622090585047348 : Int) * 9 * 39233585448566995033365059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082E0LogY ^ 2) * q11EdgeS002G029082E0LogH5)) = N3.frac (40101026906622090585047348) (353102269037102955300285531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (353102269037102955300285531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (353102269037102955300285531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40101026906622090585047348 : Int) * 353102269037102955300285531 = (40101026906622090585047348 : Int) * 353102269037102955300285531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082E0LogY ^ 2) * q11EdgeS002G029082E0LogH5)) = q11EdgeS002G029082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082E0LogY ^ 2) 4 1 q11EdgeS002G029082E0LogH5 q11EdgeS002G029082E0LogH4 q11EdgeS002G029082E0LogH5_exact hBridge32
theorem q11EdgeS002G029082E0LogH3_exact : hsum (q11EdgeS002G029082E0LogY ^ 2) 3 3 = q11EdgeS002G029082E0LogH3 := by
  have hBridge1 : q11EdgeS002G029082E0LogY = N3.frac (-310455124339) (1888568131213) := rfl
  have hInt2 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310455124339 : Int) * (-310455124339 : Int) * (3566689586233363184851369 : Int) = (96382384228343950186921 : Int) * 1888568131213 * 1888568131213 := rfl
  have hBridge6 : (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogY) = N3.frac (96382384228343950186921) (3566689586233363184851369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082E0LogY ^ 2) = (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogY) := pow_two q11EdgeS002G029082E0LogY
  have hBridge8 : (q11EdgeS002G029082E0LogY ^ 2) = N3.frac (96382384228343950186921) (3566689586233363184851369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082E0LogH3 = N3.frac (1286461413932862893936521572391558814789485143590495) (8815843300950044998520666342016996457020376473693573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082E0LogH4 = N3.frac (40101026906622090585047348) (353102269037102955300285531) := rfl
  have hInt19 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (353102269037102955300285531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1259406185850006428360095191716713779574339496241939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96382384228343950186921 : Int) * (40101026906622090585047348 : Int) * (1259406185850006428360095191716713779574339496241939 : Int) = (3865032583265209368060911524977862173592235335508 : Int) * 3566689586233363184851369 * 353102269037102955300285531 := rfl
  have hBridge23 : ((q11EdgeS002G029082E0LogY ^ 2) * q11EdgeS002G029082E0LogH4) = N3.frac (3865032583265209368060911524977862173592235335508) (1259406185850006428360095191716713779574339496241939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1259406185850006428360095191716713779574339496241939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8815843300950044998520666342016996457020376473693573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1259406185850006428360095191716713779574339496241939 + (3865032583265209368060911524977862173592235335508 : Int) * 7) * (8815843300950044998520666342016996457020376473693573 : Int) = (1286461413932862893936521572391558814789485143590495 : Int) * 7 * 1259406185850006428360095191716713779574339496241939 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082E0LogY ^ 2) * q11EdgeS002G029082E0LogH4)) = N3.frac (1286461413932862893936521572391558814789485143590495) (8815843300950044998520666342016996457020376473693573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8815843300950044998520666342016996457020376473693573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8815843300950044998520666342016996457020376473693573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1286461413932862893936521572391558814789485143590495 : Int) * 8815843300950044998520666342016996457020376473693573 = (1286461413932862893936521572391558814789485143590495 : Int) * 8815843300950044998520666342016996457020376473693573 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082E0LogY ^ 2) * q11EdgeS002G029082E0LogH4)) = q11EdgeS002G029082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082E0LogY ^ 2) 3 2 q11EdgeS002G029082E0LogH4 q11EdgeS002G029082E0LogH3 q11EdgeS002G029082E0LogH4_exact hBridge32
theorem q11EdgeS002G029082E0LogH2_exact : hsum (q11EdgeS002G029082E0LogY ^ 2) 2 4 = q11EdgeS002G029082E0LogH2 := by
  have hBridge1 : q11EdgeS002G029082E0LogY = N3.frac (-310455124339) (1888568131213) := rfl
  have hInt2 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310455124339 : Int) * (-310455124339 : Int) * (3566689586233363184851369 : Int) = (96382384228343950186921 : Int) * 1888568131213 * 1888568131213 := rfl
  have hBridge6 : (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogY) = N3.frac (96382384228343950186921) (3566689586233363184851369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082E0LogY ^ 2) = (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogY) := pow_two q11EdgeS002G029082E0LogY
  have hBridge8 : (q11EdgeS002G029082E0LogY ^ 2) = N3.frac (96382384228343950186921) (3566689586233363184851369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082E0LogH2 = N3.frac (32063337586826761785731467947828172696689899174441863483693164150050100130912) (157216882476818413361576772344686661729868669083929661188137916668242277757185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082E0LogH3 = N3.frac (1286461413932862893936521572391558814789485143590495) (8815843300950044998520666342016996457020376473693573) := rfl
  have hInt19 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8815843300950044998520666342016996457020376473693573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31443376495363682672315354468937332345973733816785932237627583333648455551437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96382384228343950186921 : Int) * (1286461413932862893936521572391558814789485143590495 : Int) * (31443376495363682672315354468937332345973733816785932237627583333648455551437 : Int) = (123992218292615822683222695778168070143233071531186249213116163280328915895 : Int) * 3566689586233363184851369 * 8815843300950044998520666342016996457020376473693573 := rfl
  have hBridge23 : ((q11EdgeS002G029082E0LogY ^ 2) * q11EdgeS002G029082E0LogH3) = N3.frac (123992218292615822683222695778168070143233071531186249213116163280328915895) (31443376495363682672315354468937332345973733816785932237627583333648455551437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31443376495363682672315354468937332345973733816785932237627583333648455551437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (157216882476818413361576772344686661729868669083929661188137916668242277757185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31443376495363682672315354468937332345973733816785932237627583333648455551437 + (123992218292615822683222695778168070143233071531186249213116163280328915895 : Int) * 5) * (157216882476818413361576772344686661729868669083929661188137916668242277757185 : Int) = (32063337586826761785731467947828172696689899174441863483693164150050100130912 : Int) * 5 * 31443376495363682672315354468937332345973733816785932237627583333648455551437 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082E0LogY ^ 2) * q11EdgeS002G029082E0LogH3)) = N3.frac (32063337586826761785731467947828172696689899174441863483693164150050100130912) (157216882476818413361576772344686661729868669083929661188137916668242277757185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (157216882476818413361576772344686661729868669083929661188137916668242277757185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (157216882476818413361576772344686661729868669083929661188137916668242277757185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32063337586826761785731467947828172696689899174441863483693164150050100130912 : Int) * 157216882476818413361576772344686661729868669083929661188137916668242277757185 = (32063337586826761785731467947828172696689899174441863483693164150050100130912 : Int) * 157216882476818413361576772344686661729868669083929661188137916668242277757185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082E0LogY ^ 2) * q11EdgeS002G029082E0LogH3)) = q11EdgeS002G029082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082E0LogY ^ 2) 2 3 q11EdgeS002G029082E0LogH3 q11EdgeS002G029082E0LogH2 q11EdgeS002G029082E0LogH3_exact hBridge32
theorem q11EdgeS002G029082E0LogH1_exact : hsum (q11EdgeS002G029082E0LogY ^ 2) 1 5 = q11EdgeS002G029082E0LogH1 := by
  have hBridge1 : q11EdgeS002G029082E0LogY = N3.frac (-310455124339) (1888568131213) := rfl
  have hInt2 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310455124339 : Int) * (-310455124339 : Int) * (3566689586233363184851369 : Int) = (96382384228343950186921 : Int) * 1888568131213 * 1888568131213 := rfl
  have hBridge6 : (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogY) = N3.frac (96382384228343950186921) (3566689586233363184851369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082E0LogY ^ 2) = (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogY) := pow_two q11EdgeS002G029082E0LogY
  have hBridge8 : (q11EdgeS002G029082E0LogY ^ 2) = N3.frac (96382384228343950186921) (3566689586233363184851369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082E0LogH1 = N3.frac (190004946759650890708985983811754433558813141028695559225127539751623850285106471742808754698602480707) (560743817510142753756972857610578833445058807127268721545804642008576747982382655772163830248896836265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082E0LogH2 = N3.frac (32063337586826761785731467947828172696689899174441863483693164150050100130912) (157216882476818413361576772344686661729868669083929661188137916668242277757185) := rfl
  have hInt19 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (157216882476818413361576772344686661729868669083929661188137916668242277757185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (560743817510142753756972857610578833445058807127268721545804642008576747982382655772163830248896836265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96382384228343950186921 : Int) * (32063337586826761785731467947828172696689899174441863483693164150050100130912 : Int) * (560743817510142753756972857610578833445058807127268721545804642008576747982382655772163830248896836265 : Int) = (3090340922936639456661697941561489077126871986272652043192659082098267624312253152087477948970201952 : Int) * 3566689586233363184851369 * 157216882476818413361576772344686661729868669083929661188137916668242277757185 := rfl
  have hBridge23 : ((q11EdgeS002G029082E0LogY ^ 2) * q11EdgeS002G029082E0LogH2) = N3.frac (3090340922936639456661697941561489077126871986272652043192659082098267624312253152087477948970201952) (560743817510142753756972857610578833445058807127268721545804642008576747982382655772163830248896836265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (560743817510142753756972857610578833445058807127268721545804642008576747982382655772163830248896836265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (560743817510142753756972857610578833445058807127268721545804642008576747982382655772163830248896836265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 560743817510142753756972857610578833445058807127268721545804642008576747982382655772163830248896836265 + (3090340922936639456661697941561489077126871986272652043192659082098267624312253152087477948970201952 : Int) * 3) * (560743817510142753756972857610578833445058807127268721545804642008576747982382655772163830248896836265 : Int) = (190004946759650890708985983811754433558813141028695559225127539751623850285106471742808754698602480707 : Int) * 3 * 560743817510142753756972857610578833445058807127268721545804642008576747982382655772163830248896836265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082E0LogY ^ 2) * q11EdgeS002G029082E0LogH2)) = N3.frac (190004946759650890708985983811754433558813141028695559225127539751623850285106471742808754698602480707) (560743817510142753756972857610578833445058807127268721545804642008576747982382655772163830248896836265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (560743817510142753756972857610578833445058807127268721545804642008576747982382655772163830248896836265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (560743817510142753756972857610578833445058807127268721545804642008576747982382655772163830248896836265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (190004946759650890708985983811754433558813141028695559225127539751623850285106471742808754698602480707 : Int) * 560743817510142753756972857610578833445058807127268721545804642008576747982382655772163830248896836265 = (190004946759650890708985983811754433558813141028695559225127539751623850285106471742808754698602480707 : Int) * 560743817510142753756972857610578833445058807127268721545804642008576747982382655772163830248896836265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082E0LogY ^ 2) * q11EdgeS002G029082E0LogH2)) = q11EdgeS002G029082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082E0LogY ^ 2) 1 4 q11EdgeS002G029082E0LogH2 q11EdgeS002G029082E0LogH1 q11EdgeS002G029082E0LogH2_exact hBridge32
theorem q11EdgeS002G029082E0LogH0_exact : hsum (q11EdgeS002G029082E0LogY ^ 2) 0 6 = q11EdgeS002G029082E0LogH0 := by
  have hBridge1 : q11EdgeS002G029082E0LogY = N3.frac (-310455124339) (1888568131213) := rfl
  have hInt2 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310455124339 : Int) * (-310455124339 : Int) * (3566689586233363184851369 : Int) = (96382384228343950186921 : Int) * 1888568131213 * 1888568131213 := rfl
  have hBridge6 : (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogY) = N3.frac (96382384228343950186921) (3566689586233363184851369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082E0LogY ^ 2) = (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogY) := pow_two q11EdgeS002G029082E0LogY
  have hBridge8 : (q11EdgeS002G029082E0LogY ^ 2) = N3.frac (96382384228343950186921) (3566689586233363184851369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082E0LogH0 = N3.frac (2018312264242042280290649053606491406766817731617000219728680135751588465873668022475957554126374633659284233132952765300329932) (1999999134458167572338239234605360243057423284005217428910702832291122827005342507289333891844993403153332062483500118354096785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082E0LogH1 = N3.frac (190004946759650890708985983811754433558813141028695559225127539751623850285106471742808754698602480707) (560743817510142753756972857610578833445058807127268721545804642008576747982382655772163830248896836265) := rfl
  have hInt19 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (560743817510142753756972857610578833445058807127268721545804642008576747982382655772163830248896836265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1999999134458167572338239234605360243057423284005217428910702832291122827005342507289333891844993403153332062483500118354096785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96382384228343950186921 : Int) * (190004946759650890708985983811754433558813141028695559225127539751623850285106471742808754698602480707 : Int) * (1999999134458167572338239234605360243057423284005217428910702832291122827005342507289333891844993403153332062483500118354096785 : Int) = (18313129783874707952409819001131163709394447611782790817977303460465638868325515186623662281381230505952170649452646946233147 : Int) * 3566689586233363184851369 * 560743817510142753756972857610578833445058807127268721545804642008576747982382655772163830248896836265 := rfl
  have hBridge23 : ((q11EdgeS002G029082E0LogY ^ 2) * q11EdgeS002G029082E0LogH1) = N3.frac (18313129783874707952409819001131163709394447611782790817977303460465638868325515186623662281381230505952170649452646946233147) (1999999134458167572338239234605360243057423284005217428910702832291122827005342507289333891844993403153332062483500118354096785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1999999134458167572338239234605360243057423284005217428910702832291122827005342507289333891844993403153332062483500118354096785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1999999134458167572338239234605360243057423284005217428910702832291122827005342507289333891844993403153332062483500118354096785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1999999134458167572338239234605360243057423284005217428910702832291122827005342507289333891844993403153332062483500118354096785 + (18313129783874707952409819001131163709394447611782790817977303460465638868325515186623662281381230505952170649452646946233147 : Int) * 1) * (1999999134458167572338239234605360243057423284005217428910702832291122827005342507289333891844993403153332062483500118354096785 : Int) = (2018312264242042280290649053606491406766817731617000219728680135751588465873668022475957554126374633659284233132952765300329932 : Int) * 1 * 1999999134458167572338239234605360243057423284005217428910702832291122827005342507289333891844993403153332062483500118354096785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082E0LogY ^ 2) * q11EdgeS002G029082E0LogH1)) = N3.frac (2018312264242042280290649053606491406766817731617000219728680135751588465873668022475957554126374633659284233132952765300329932) (1999999134458167572338239234605360243057423284005217428910702832291122827005342507289333891844993403153332062483500118354096785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1999999134458167572338239234605360243057423284005217428910702832291122827005342507289333891844993403153332062483500118354096785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1999999134458167572338239234605360243057423284005217428910702832291122827005342507289333891844993403153332062483500118354096785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2018312264242042280290649053606491406766817731617000219728680135751588465873668022475957554126374633659284233132952765300329932 : Int) * 1999999134458167572338239234605360243057423284005217428910702832291122827005342507289333891844993403153332062483500118354096785 = (2018312264242042280290649053606491406766817731617000219728680135751588465873668022475957554126374633659284233132952765300329932 : Int) * 1999999134458167572338239234605360243057423284005217428910702832291122827005342507289333891844993403153332062483500118354096785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082E0LogY ^ 2) * q11EdgeS002G029082E0LogH1)) = q11EdgeS002G029082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082E0LogY ^ 2) 0 5 q11EdgeS002G029082E0LogH1 q11EdgeS002G029082E0LogH0 q11EdgeS002G029082E0LogH1_exact hBridge32
theorem q11EdgeS002G029082E0LogP0_exact : (q11EdgeS002G029082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G029082E0LogP0 := by
  have hBridge1 : q11EdgeS002G029082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G029082E0LogP1_exact : (q11EdgeS002G029082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G029082E0LogP1 := by
  have hBridge1 : q11EdgeS002G029082E0LogP1 = N3.frac (96382384228343950186921) (3566689586233363184851369) := rfl
  have hBridge2 : q11EdgeS002G029082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082E0LogY = N3.frac (-310455124339) (1888568131213) := rfl
  have hInt4 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310455124339 : Int) * (-310455124339 : Int) * (3566689586233363184851369 : Int) = (96382384228343950186921 : Int) * 1888568131213 * 1888568131213 := rfl
  have hBridge8 : (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogY) = N3.frac (96382384228343950186921) (3566689586233363184851369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082E0LogY ^ 2) = (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogY) := pow_two q11EdgeS002G029082E0LogY
  have hBridge10 : (q11EdgeS002G029082E0LogY ^ 2) = N3.frac (96382384228343950186921) (3566689586233363184851369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (96382384228343950186921 : Int) * (3566689586233363184851369 : Int) = (96382384228343950186921 : Int) * 1 * 3566689586233363184851369 := rfl
  have hBridge15 : (q11EdgeS002G029082E0LogP0 * (q11EdgeS002G029082E0LogY ^ 2)) = N3.frac (96382384228343950186921) (3566689586233363184851369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96382384228343950186921 : Int) * 3566689586233363184851369 = (96382384228343950186921 : Int) * 3566689586233363184851369 := rfl
  have hBridge19 : (q11EdgeS002G029082E0LogP0 * (q11EdgeS002G029082E0LogY ^ 2)) = q11EdgeS002G029082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082E0LogY ^ 2) 0 q11EdgeS002G029082E0LogP0 q11EdgeS002G029082E0LogP1 q11EdgeS002G029082E0LogP0_exact hBridge19
theorem q11EdgeS002G029082E0LogP2_exact : (q11EdgeS002G029082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G029082E0LogP2 := by
  have hBridge1 : q11EdgeS002G029082E0LogP2 = N3.frac (9289563989540124634126342786295058990839460241) (12721274604545519478384799916330442217922621174161) := rfl
  have hBridge2 : q11EdgeS002G029082E0LogP1 = N3.frac (96382384228343950186921) (3566689586233363184851369) := rfl
  have hBridge3 : q11EdgeS002G029082E0LogY = N3.frac (-310455124339) (1888568131213) := rfl
  have hInt4 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310455124339 : Int) * (-310455124339 : Int) * (3566689586233363184851369 : Int) = (96382384228343950186921 : Int) * 1888568131213 * 1888568131213 := rfl
  have hBridge8 : (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogY) = N3.frac (96382384228343950186921) (3566689586233363184851369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082E0LogY ^ 2) = (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogY) := pow_two q11EdgeS002G029082E0LogY
  have hBridge10 : (q11EdgeS002G029082E0LogY ^ 2) = N3.frac (96382384228343950186921) (3566689586233363184851369) := hBridge9.trans hBridge8
  have hInt11 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12721274604545519478384799916330442217922621174161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96382384228343950186921 : Int) * (96382384228343950186921 : Int) * (12721274604545519478384799916330442217922621174161 : Int) = (9289563989540124634126342786295058990839460241 : Int) * 3566689586233363184851369 * 3566689586233363184851369 := rfl
  have hBridge15 : (q11EdgeS002G029082E0LogP1 * (q11EdgeS002G029082E0LogY ^ 2)) = N3.frac (9289563989540124634126342786295058990839460241) (12721274604545519478384799916330442217922621174161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12721274604545519478384799916330442217922621174161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12721274604545519478384799916330442217922621174161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9289563989540124634126342786295058990839460241 : Int) * 12721274604545519478384799916330442217922621174161 = (9289563989540124634126342786295058990839460241 : Int) * 12721274604545519478384799916330442217922621174161 := rfl
  have hBridge19 : (q11EdgeS002G029082E0LogP1 * (q11EdgeS002G029082E0LogY ^ 2)) = q11EdgeS002G029082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082E0LogY ^ 2) 1 q11EdgeS002G029082E0LogP1 q11EdgeS002G029082E0LogP2 q11EdgeS002G029082E0LogP1_exact hBridge19
theorem q11EdgeS002G029082E0LogP3_exact : (q11EdgeS002G029082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G029082E0LogP3 := by
  have hBridge1 : q11EdgeS002G029082E0LogP3 = N3.frac (895350325753644012779990007881863860569891094709149432924594697707961) (45372837655647449743600800099476670051910149807771907990804593555048276409) := rfl
  have hBridge2 : q11EdgeS002G029082E0LogP2 = N3.frac (9289563989540124634126342786295058990839460241) (12721274604545519478384799916330442217922621174161) := rfl
  have hBridge3 : q11EdgeS002G029082E0LogY = N3.frac (-310455124339) (1888568131213) := rfl
  have hInt4 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310455124339 : Int) * (-310455124339 : Int) * (3566689586233363184851369 : Int) = (96382384228343950186921 : Int) * 1888568131213 * 1888568131213 := rfl
  have hBridge8 : (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogY) = N3.frac (96382384228343950186921) (3566689586233363184851369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082E0LogY ^ 2) = (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogY) := pow_two q11EdgeS002G029082E0LogY
  have hBridge10 : (q11EdgeS002G029082E0LogY ^ 2) = N3.frac (96382384228343950186921) (3566689586233363184851369) := hBridge9.trans hBridge8
  have hInt11 : (12721274604545519478384799916330442217922621174161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45372837655647449743600800099476670051910149807771907990804593555048276409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9289563989540124634126342786295058990839460241 : Int) * (96382384228343950186921 : Int) * (45372837655647449743600800099476670051910149807771907990804593555048276409 : Int) = (895350325753644012779990007881863860569891094709149432924594697707961 : Int) * 12721274604545519478384799916330442217922621174161 * 3566689586233363184851369 := rfl
  have hBridge15 : (q11EdgeS002G029082E0LogP2 * (q11EdgeS002G029082E0LogY ^ 2)) = N3.frac (895350325753644012779990007881863860569891094709149432924594697707961) (45372837655647449743600800099476670051910149807771907990804593555048276409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45372837655647449743600800099476670051910149807771907990804593555048276409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45372837655647449743600800099476670051910149807771907990804593555048276409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (895350325753644012779990007881863860569891094709149432924594697707961 : Int) * 45372837655647449743600800099476670051910149807771907990804593555048276409 = (895350325753644012779990007881863860569891094709149432924594697707961 : Int) * 45372837655647449743600800099476670051910149807771907990804593555048276409 := rfl
  have hBridge19 : (q11EdgeS002G029082E0LogP2 * (q11EdgeS002G029082E0LogY ^ 2)) = q11EdgeS002G029082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082E0LogY ^ 2) 2 q11EdgeS002G029082E0LogP2 q11EdgeS002G029082E0LogP3 q11EdgeS002G029082E0LogP2_exact hBridge19
theorem q11EdgeS002G029082E0LogP4_exact : (q11EdgeS002G029082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G029082E0LogP4 := by
  have hBridge1 : q11EdgeS002G029082E0LogP4 = N3.frac (86295999115760636822795483468063121118294141876501667274816425167243543534413926676219778081) (161830827564254762989025355731768783101027072764002517040636260319935569403285037740884222294053921) := rfl
  have hBridge2 : q11EdgeS002G029082E0LogP3 = N3.frac (895350325753644012779990007881863860569891094709149432924594697707961) (45372837655647449743600800099476670051910149807771907990804593555048276409) := rfl
  have hBridge3 : q11EdgeS002G029082E0LogY = N3.frac (-310455124339) (1888568131213) := rfl
  have hInt4 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310455124339 : Int) * (-310455124339 : Int) * (3566689586233363184851369 : Int) = (96382384228343950186921 : Int) * 1888568131213 * 1888568131213 := rfl
  have hBridge8 : (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogY) = N3.frac (96382384228343950186921) (3566689586233363184851369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082E0LogY ^ 2) = (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogY) := pow_two q11EdgeS002G029082E0LogY
  have hBridge10 : (q11EdgeS002G029082E0LogY ^ 2) = N3.frac (96382384228343950186921) (3566689586233363184851369) := hBridge9.trans hBridge8
  have hInt11 : (45372837655647449743600800099476670051910149807771907990804593555048276409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (161830827564254762989025355731768783101027072764002517040636260319935569403285037740884222294053921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (895350325753644012779990007881863860569891094709149432924594697707961 : Int) * (96382384228343950186921 : Int) * (161830827564254762989025355731768783101027072764002517040636260319935569403285037740884222294053921 : Int) = (86295999115760636822795483468063121118294141876501667274816425167243543534413926676219778081 : Int) * 45372837655647449743600800099476670051910149807771907990804593555048276409 * 3566689586233363184851369 := rfl
  have hBridge15 : (q11EdgeS002G029082E0LogP3 * (q11EdgeS002G029082E0LogY ^ 2)) = N3.frac (86295999115760636822795483468063121118294141876501667274816425167243543534413926676219778081) (161830827564254762989025355731768783101027072764002517040636260319935569403285037740884222294053921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (161830827564254762989025355731768783101027072764002517040636260319935569403285037740884222294053921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (161830827564254762989025355731768783101027072764002517040636260319935569403285037740884222294053921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86295999115760636822795483468063121118294141876501667274816425167243543534413926676219778081 : Int) * 161830827564254762989025355731768783101027072764002517040636260319935569403285037740884222294053921 = (86295999115760636822795483468063121118294141876501667274816425167243543534413926676219778081 : Int) * 161830827564254762989025355731768783101027072764002517040636260319935569403285037740884222294053921 := rfl
  have hBridge19 : (q11EdgeS002G029082E0LogP3 * (q11EdgeS002G029082E0LogY ^ 2)) = q11EdgeS002G029082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082E0LogY ^ 2) 3 q11EdgeS002G029082E0LogP3 q11EdgeS002G029082E0LogP4 q11EdgeS002G029082E0LogP3_exact hBridge19
theorem q11EdgeS002G029082E0LogP5_exact : (q11EdgeS002G029082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G029082E0LogP5 := by
  have hBridge1 : q11EdgeS002G029082E0LogP5 = N3.frac (8317414144144071473759039758434176208672921898104992552415052400791417630698362647186625672652305887384637088678601) (577200327404954566331382174489281455427827787591693341676970514369732417606159453763155524341989438139489772722510856667849) := rfl
  have hBridge2 : q11EdgeS002G029082E0LogP4 = N3.frac (86295999115760636822795483468063121118294141876501667274816425167243543534413926676219778081) (161830827564254762989025355731768783101027072764002517040636260319935569403285037740884222294053921) := rfl
  have hBridge3 : q11EdgeS002G029082E0LogY = N3.frac (-310455124339) (1888568131213) := rfl
  have hInt4 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310455124339 : Int) * (-310455124339 : Int) * (3566689586233363184851369 : Int) = (96382384228343950186921 : Int) * 1888568131213 * 1888568131213 := rfl
  have hBridge8 : (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogY) = N3.frac (96382384228343950186921) (3566689586233363184851369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082E0LogY ^ 2) = (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogY) := pow_two q11EdgeS002G029082E0LogY
  have hBridge10 : (q11EdgeS002G029082E0LogY ^ 2) = N3.frac (96382384228343950186921) (3566689586233363184851369) := hBridge9.trans hBridge8
  have hInt11 : (161830827564254762989025355731768783101027072764002517040636260319935569403285037740884222294053921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (577200327404954566331382174489281455427827787591693341676970514369732417606159453763155524341989438139489772722510856667849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86295999115760636822795483468063121118294141876501667274816425167243543534413926676219778081 : Int) * (96382384228343950186921 : Int) * (577200327404954566331382174489281455427827787591693341676970514369732417606159453763155524341989438139489772722510856667849 : Int) = (8317414144144071473759039758434176208672921898104992552415052400791417630698362647186625672652305887384637088678601 : Int) * 161830827564254762989025355731768783101027072764002517040636260319935569403285037740884222294053921 * 3566689586233363184851369 := rfl
  have hBridge15 : (q11EdgeS002G029082E0LogP4 * (q11EdgeS002G029082E0LogY ^ 2)) = N3.frac (8317414144144071473759039758434176208672921898104992552415052400791417630698362647186625672652305887384637088678601) (577200327404954566331382174489281455427827787591693341676970514369732417606159453763155524341989438139489772722510856667849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (577200327404954566331382174489281455427827787591693341676970514369732417606159453763155524341989438139489772722510856667849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (577200327404954566331382174489281455427827787591693341676970514369732417606159453763155524341989438139489772722510856667849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8317414144144071473759039758434176208672921898104992552415052400791417630698362647186625672652305887384637088678601 : Int) * 577200327404954566331382174489281455427827787591693341676970514369732417606159453763155524341989438139489772722510856667849 = (8317414144144071473759039758434176208672921898104992552415052400791417630698362647186625672652305887384637088678601 : Int) * 577200327404954566331382174489281455427827787591693341676970514369732417606159453763155524341989438139489772722510856667849 := rfl
  have hBridge19 : (q11EdgeS002G029082E0LogP4 * (q11EdgeS002G029082E0LogY ^ 2)) = q11EdgeS002G029082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082E0LogY ^ 2) 4 q11EdgeS002G029082E0LogP4 q11EdgeS002G029082E0LogP5 q11EdgeS002G029082E0LogP4_exact hBridge19
theorem q11EdgeS002G029082E0LogP6_exact : (q11EdgeS002G029082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G029082E0LogP6 := by
  have hBridge1 : q11EdgeS002G029082E0LogP6 = N3.frac (801652205827156449121715712106684480662396769955838159860150456127918735530009214534035835584651982162972607873167845085979782066842777521) (2058694396925739163237760147253814343240001349428269700006998075491078074800111193241531065955752354572629503505003915706496439620082218601665935281) := rfl
  have hBridge2 : q11EdgeS002G029082E0LogP5 = N3.frac (8317414144144071473759039758434176208672921898104992552415052400791417630698362647186625672652305887384637088678601) (577200327404954566331382174489281455427827787591693341676970514369732417606159453763155524341989438139489772722510856667849) := rfl
  have hBridge3 : q11EdgeS002G029082E0LogY = N3.frac (-310455124339) (1888568131213) := rfl
  have hInt4 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310455124339 : Int) * (-310455124339 : Int) * (3566689586233363184851369 : Int) = (96382384228343950186921 : Int) * 1888568131213 * 1888568131213 := rfl
  have hBridge8 : (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogY) = N3.frac (96382384228343950186921) (3566689586233363184851369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082E0LogY ^ 2) = (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogY) := pow_two q11EdgeS002G029082E0LogY
  have hBridge10 : (q11EdgeS002G029082E0LogY ^ 2) = N3.frac (96382384228343950186921) (3566689586233363184851369) := hBridge9.trans hBridge8
  have hInt11 : (577200327404954566331382174489281455427827787591693341676970514369732417606159453763155524341989438139489772722510856667849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2058694396925739163237760147253814343240001349428269700006998075491078074800111193241531065955752354572629503505003915706496439620082218601665935281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8317414144144071473759039758434176208672921898104992552415052400791417630698362647186625672652305887384637088678601 : Int) * (96382384228343950186921 : Int) * (2058694396925739163237760147253814343240001349428269700006998075491078074800111193241531065955752354572629503505003915706496439620082218601665935281 : Int) = (801652205827156449121715712106684480662396769955838159860150456127918735530009214534035835584651982162972607873167845085979782066842777521 : Int) * 577200327404954566331382174489281455427827787591693341676970514369732417606159453763155524341989438139489772722510856667849 * 3566689586233363184851369 := rfl
  have hBridge15 : (q11EdgeS002G029082E0LogP5 * (q11EdgeS002G029082E0LogY ^ 2)) = N3.frac (801652205827156449121715712106684480662396769955838159860150456127918735530009214534035835584651982162972607873167845085979782066842777521) (2058694396925739163237760147253814343240001349428269700006998075491078074800111193241531065955752354572629503505003915706496439620082218601665935281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2058694396925739163237760147253814343240001349428269700006998075491078074800111193241531065955752354572629503505003915706496439620082218601665935281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2058694396925739163237760147253814343240001349428269700006998075491078074800111193241531065955752354572629503505003915706496439620082218601665935281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (801652205827156449121715712106684480662396769955838159860150456127918735530009214534035835584651982162972607873167845085979782066842777521 : Int) * 2058694396925739163237760147253814343240001349428269700006998075491078074800111193241531065955752354572629503505003915706496439620082218601665935281 = (801652205827156449121715712106684480662396769955838159860150456127918735530009214534035835584651982162972607873167845085979782066842777521 : Int) * 2058694396925739163237760147253814343240001349428269700006998075491078074800111193241531065955752354572629503505003915706496439620082218601665935281 := rfl
  have hBridge19 : (q11EdgeS002G029082E0LogP5 * (q11EdgeS002G029082E0LogY ^ 2)) = q11EdgeS002G029082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082E0LogY ^ 2) 5 q11EdgeS002G029082E0LogP5 q11EdgeS002G029082E0LogP6 q11EdgeS002G029082E0LogP5_exact hBridge19
def q11EdgeS002G029082E0LogPositive : QI := ⟨((1921570389547 : Rat) / 1099511627776), ((1921570389839 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G029082E0LogPositive_exact : logPos q11EdgeS002G029082E0LogArgument q11EdgeS002G029082E0LogK = q11EdgeS002G029082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G029082E0LogArgument q11EdgeS002G029082E0LogK q11EdgeS002G029082E0LogDown q11EdgeS002G029082E0LogUp q11EdgeS002G029082E0LogY q11EdgeS002G029082E0LogH0 q11EdgeS002G029082E0LogP6 q11EdgeS002G029082E0LogPositive
    q11EdgeS002G029082E0LogDown_exact q11EdgeS002G029082E0LogUp_exact q11EdgeS002G029082E0LogY_exact q11EdgeS002G029082E0LogH0_exact q11EdgeS002G029082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082E0LogDown = N3.frac (789056503437) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G029082E0LogUp = N3.frac (394528251719) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G029082E0LogY = N3.frac (-310455124339) (1888568131213) := rfl
  have hBridge7 : q11EdgeS002G029082E0LogH0 = N3.frac (2018312264242042280290649053606491406766817731617000219728680135751588465873668022475957554126374633659284233132952765300329932) (1999999134458167572338239234605360243057423284005217428910702832291122827005342507289333891844993403153332062483500118354096785) := rfl
  have hBridge8 : q11EdgeS002G029082E0LogP6 = N3.frac (801652205827156449121715712106684480662396769955838159860150456127918735530009214534035835584651982162972607873167845085979782066842777521) (2058694396925739163237760147253814343240001349428269700006998075491078074800111193241531065955752354572629503505003915706496439620082218601665935281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (789056503437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 789056503436 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G029082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1888568131213 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1888568131212 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-310455124339 : Int) * 1 < (0 : Int) * 1888568131213 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310455124338 rfl
  have hBridge16 : q11EdgeS002G029082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G029082E0LogY) = N3.frac (310455124339) (1888568131213) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-310455124339) (1888568131213))
  have hInt18 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1999999134458167572338239234605360243057423284005217428910702832291122827005342507289333891844993403153332062483500118354096785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3777134627791279045415225464037560673783605348920846833459622726234431988566925188158409138409283452063601434538498766167260886649981450205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-310455124339 : Int) * (2018312264242042280290649053606491406766817731617000219728680135751588465873668022475957554126374633659284233132952765300329932 : Int) * (3777134627791279045415225464037560673783605348920846833459622726234431988566925188158409138409283452063601434538498766167260886649981450205 : Int) = (-626595384950191859718928540996415966065327424848505734742057712389118796389567864183781649104389959411988661159033114269527813716783414948 : Int) * 1888568131213 * 1999999134458167572338239234605360243057423284005217428910702832291122827005342507289333891844993403153332062483500118354096785 := rfl
  have hBridge22 : (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogH0) = N3.frac (-626595384950191859718928540996415966065327424848505734742057712389118796389567864183781649104389959411988661159033114269527813716783414948) (3777134627791279045415225464037560673783605348920846833459622726234431988566925188158409138409283452063601434538498766167260886649981450205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3777134627791279045415225464037560673783605348920846833459622726234431988566925188158409138409283452063601434538498766167260886649981450205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3777134627791279045415225464037560673783605348920846833459622726234431988566925188158409138409283452063601434538498766167260886649981450205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-626595384950191859718928540996415966065327424848505734742057712389118796389567864183781649104389959411988661159033114269527813716783414948 : Int) * (3777134627791279045415225464037560673783605348920846833459622726234431988566925188158409138409283452063601434538498766167260886649981450205 : Int) = (-1253190769900383719437857081992831932130654849697011469484115424778237592779135728367563298208779918823977322318066228539055627433566829896 : Int) * 1 * 3777134627791279045415225464037560673783605348920846833459622726234431988566925188158409138409283452063601434538498766167260886649981450205 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogH0)) = N3.frac (-1253190769900383719437857081992831932130654849697011469484115424778237592779135728367563298208779918823977322318066228539055627433566829896) (3777134627791279045415225464037560673783605348920846833459622726234431988566925188158409138409283452063601434538498766167260886649981450205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2058694396925739163237760147253814343240001349428269700006998075491078074800111193241531065955752354572629503505003915706496439620082218601665935281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3887984629940717263854623031695063848198824288037345513334368488452272816979923824744761840970939070022655456713873278480065359576936767289959181442159974025853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (310455124339 : Int) * (801652205827156449121715712106684480662396769955838159860150456127918735530009214534035835584651982162972607873167845085979782066842777521 : Int) * (3887984629940717263854623031695063848198824288037345513334368488452272816979923824744761840970939070022655456713873278480065359576936767289959181442159974025853 : Int) = (248877035236703475754887978747090658077086030298391715458343968708440575528256667763979821283914891882448471139115413687984543387201796904446169183619 : Int) * 1888568131213 * 2058694396925739163237760147253814343240001349428269700006998075491078074800111193241531065955752354572629503505003915706496439620082218601665935281 := rfl
  have hBridge32 : ((-q11EdgeS002G029082E0LogY) * q11EdgeS002G029082E0LogP6) = N3.frac (248877035236703475754887978747090658077086030298391715458343968708440575528256667763979821283914891882448471139115413687984543387201796904446169183619) (3887984629940717263854623031695063848198824288037345513334368488452272816979923824744761840970939070022655456713873278480065359576936767289959181442159974025853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1888568131213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-310455124339 : Int) * (-310455124339 : Int) * (3566689586233363184851369 : Int) = (96382384228343950186921 : Int) * 1888568131213 * 1888568131213 := rfl
  have hBridge37 : (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogY) = N3.frac (96382384228343950186921) (3566689586233363184851369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G029082E0LogY ^ 2) = (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogY) := pow_two q11EdgeS002G029082E0LogY
  have hBridge39 : (q11EdgeS002G029082E0LogY ^ 2) = N3.frac (96382384228343950186921) (3566689586233363184851369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3566689586233363184851369 - (96382384228343950186921 : Int) * 1) * (3566689586233363184851369 : Int) = (3470307202005019234664448 : Int) * 1 * 3566689586233363184851369 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G029082E0LogY ^ 2)) = N3.frac (3470307202005019234664448) (3566689586233363184851369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3887984629940717263854623031695063848198824288037345513334368488452272816979923824744761840970939070022655456713873278480065359576936767289959181442159974025853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3566689586233363184851369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3782919913929761428326764470464136862244743741075175869921465427898780774348124125157301858009676357665405782670271395133564111066862185721288245603764824702976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3470307202005019234664448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (248877035236703475754887978747090658077086030298391715458343968708440575528256667763979821283914891882448471139115413687984543387201796904446169183619 : Int) * 3566689586233363184851369 * (3782919913929761428326764470464136862244743741075175869921465427898780774348124125157301858009676357665405782670271395133564111066862185721288245603764824702976 : Int) = (248877035236703475754887978747090658077086030298391715458343968708440575528256667763979821283914891882448471139115413687984543387201796904446169183619 : Int) * 3887984629940717263854623031695063848198824288037345513334368488452272816979923824744761840970939070022655456713873278480065359576936767289959181442159974025853 * (3470307202005019234664448 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G029082E0LogY) * q11EdgeS002G029082E0LogP6) / ((1 : Rat) - (q11EdgeS002G029082E0LogY ^ 2))) = N3.frac (248877035236703475754887978747090658077086030298391715458343968708440575528256667763979821283914891882448471139115413687984543387201796904446169183619) (3782919913929761428326764470464136862244743741075175869921465427898780774348124125157301858009676357665405782670271395133564111066862185721288245603764824702976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3782919913929761428326764470464136862244743741075175869921465427898780774348124125157301858009676357665405782670271395133564111066862185721288245603764824702976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1891459956964880714163382235232068431122371870537587934960732713949390387174062062578650929004838178832702891335135697566782055533431092860644122801882412351488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (248877035236703475754887978747090658077086030298391715458343968708440575528256667763979821283914891882448471139115413687984543387201796904446169183619 : Int) * (1891459956964880714163382235232068431122371870537587934960732713949390387174062062578650929004838178832702891335135697566782055533431092860644122801882412351488 : Int) = (248877035236703475754887978747090658077086030298391715458343968708440575528256667763979821283914891882448471139115413687984543387201796904446169183619 : Int) * 1 * 3782919913929761428326764470464136862244743741075175869921465427898780774348124125157301858009676357665405782670271395133564111066862185721288245603764824702976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G029082E0LogY) * q11EdgeS002G029082E0LogP6) / ((1 : Rat) - (q11EdgeS002G029082E0LogY ^ 2)))) = N3.frac (248877035236703475754887978747090658077086030298391715458343968708440575528256667763979821283914891882448471139115413687984543387201796904446169183619) (1891459956964880714163382235232068431122371870537587934960732713949390387174062062578650929004838178832702891335135697566782055533431092860644122801882412351488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G029082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G029082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G029082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G029082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((394528251719 : Int) * 1099511627776 - (789056503437 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G029082E0LogUp - q11EdgeS002G029082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (789056503437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (789056503437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (789056503437 : Int) = (1 : Int) * 1099511627776 * (789056503437 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G029082E0LogUp - q11EdgeS002G029082E0LogDown) / q11EdgeS002G029082E0LogDown) = N3.frac (1) (789056503437) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3777134627791279045415225464037560673783605348920846833459622726234431988566925188158409138409283452063601434538498766167260886649981450205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1891459956964880714163382235232068431122371870537587934960732713949390387174062062578650929004838178832702891335135697566782055533431092860644122801882412351488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2184636250294437224858706481693039037946339510470914064879646284611545897186041682278341823000588096551771839492081730689633274141112912254043961836174186265968640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1253190769900383719437857081992831932130654849697011469484115424778237592779135728367563298208779918823977322318066228539055627433566829896 : Int) * 1891459956964880714163382235232068431122371870537587934960732713949390387174062062578650929004838178832702891335135697566782055533431092860644122801882412351488 - (248877035236703475754887978747090658077086030298391715458343968708440575528256667763979821283914891882448471139115413687984543387201796904446169183619 : Int) * 3777134627791279045415225464037560673783605348920846833459622726234431988566925188158409138409283452063601434538498766167260886649981450205) * (2184636250294437224858706481693039037946339510470914064879646284611545897186041682278341823000588096551771839492081730689633274141112912254043961836174186265968640 : Int) = (-724826159332705726145424698887370328988674910426663612883232842428505897618970666708182488192421871345207736384289069850049063284533016627188414741779464182869513 : Int) * 3777134627791279045415225464037560673783605348920846833459622726234431988566925188158409138409283452063601434538498766167260886649981450205 * 1891459956964880714163382235232068431122371870537587934960732713949390387174062062578650929004838178832702891335135697566782055533431092860644122801882412351488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082E0LogY) * q11EdgeS002G029082E0LogP6) / ((1 : Rat) - (q11EdgeS002G029082E0LogY ^ 2))))) = N3.frac (-724826159332705726145424698887370328988674910426663612883232842428505897618970666708182488192421871345207736384289069850049063284533016627188414741779464182869513) (2184636250294437224858706481693039037946339510470914064879646284611545897186041682278341823000588096551771839492081730689633274141112912254043961836174186265968640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G029082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2184636250294437224858706481693039037946339510470914064879646284611545897186041682278341823000588096551771839492081730689633274141112912254043961836174186265968640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (208343148259586069570418022317222503466257048651782423484768513165621366232494514682611639308985528617074188183983014172519042410002986169247051414124888064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-724826159332705726145424698887370328988674910426663612883232842428505897618970666708182488192421871345207736384289069850049063284533016627188414741779464182869513 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 2184636250294437224858706481693039037946339510470914064879646284611545897186041682278341823000588096551771839492081730689633274141112912254043961836174186265968640) * (208343148259586069570418022317222503466257048651782423484768513165621366232494514682611639308985528617074188183983014172519042410002986169247051414124888064000000000000000000000 : Int) = (364112588213845704417441379308181590113883622068747453660704002820297018023799233889054134279703561196074088530321602086354266049202318229089583988667456128493733208649025530439 : Int) * 2184636250294437224858706481693039037946339510470914064879646284611545897186041682278341823000588096551771839492081730689633274141112912254043961836174186265968640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082E0LogY) * q11EdgeS002G029082E0LogP6) / ((1 : Rat) - (q11EdgeS002G029082E0LogY ^ 2))))) + ((q11EdgeS002G029082E0LogK : Rat) * L2.lo)) = N3.frac (364112588213845704417441379308181590113883622068747453660704002820297018023799233889054134279703561196074088530321602086354266049202318229089583988667456128493733208649025530439) (208343148259586069570418022317222503466257048651782423484768513165621366232494514682611639308985528617074188183983014172519042410002986169247051414124888064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3777134627791279045415225464037560673783605348920846833459622726234431988566925188158409138409283452063601434538498766167260886649981450205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1891459956964880714163382235232068431122371870537587934960732713949390387174062062578650929004838178832702891335135697566782055533431092860644122801882412351488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2184636250294437224858706481693039037946339510470914064879646284611545897186041682278341823000588096551771839492081730689633274141112912254043961836174186265968640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1253190769900383719437857081992831932130654849697011469484115424778237592779135728367563298208779918823977322318066228539055627433566829896 : Int) * 1891459956964880714163382235232068431122371870537587934960732713949390387174062062578650929004838178832702891335135697566782055533431092860644122801882412351488 + (248877035236703475754887978747090658077086030298391715458343968708440575528256667763979821283914891882448471139115413687984543387201796904446169183619 : Int) * 3777134627791279045415225464037560673783605348920846833459622726234431988566925188158409138409283452063601434538498766167260886649981450205) * (2184636250294437224858706481693039037946339510470914064879646284611545897186041682278341823000588096551771839492081730689633274141112912254043961836174186265968640 : Int) = (-724826158757799774748639669893579098082895490268594882893947979719731329902472937237909585657628484179364336135833101518692457665288721402752263892508813368709623 : Int) * 3777134627791279045415225464037560673783605348920846833459622726234431988566925188158409138409283452063601434538498766167260886649981450205 * 1891459956964880714163382235232068431122371870537587934960732713949390387174062062578650929004838178832702891335135697566782055533431092860644122801882412351488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082E0LogY) * q11EdgeS002G029082E0LogP6) / ((1 : Rat) - (q11EdgeS002G029082E0LogY ^ 2))))) = N3.frac (-724826158757799774748639669893579098082895490268594882893947979719731329902472937237909585657628484179364336135833101518692457665288721402752263892508813368709623) (2184636250294437224858706481693039037946339510470914064879646284611545897186041682278341823000588096551771839492081730689633274141112912254043961836174186265968640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2184636250294437224858706481693039037946339510470914064879646284611545897186041682278341823000588096551771839492081730689633274141112912254043961836174186265968640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (789056503437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2184636250294437224858706481693039037946339510470914064879646284611545897186041682278341823000588096551771839492081730689633274141112912254043961836174186265968640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-724826158757799774748639669893579098082895490268594882893947979719731329902472937237909585657628484179364336135833101518692457665288721402752263892508813368709623 : Int) * 789056503437 + (1 : Int) * 2184636250294437224858706481693039037946339510470914064879646284611545897186041682278341823000588096551771839492081730689633274141112912254043961836174186265968640) * (2184636250294437224858706481693039037946339510470914064879646284611545897186041682278341823000588096551771839492081730689633274141112912254043961836174186265968640 : Int) = (-724826158755031105786685079819711408763043501411504099396632019221839619925611028481424262634196972505021012848040947598978915341470099659979078471258743609446903 : Int) * 2184636250294437224858706481693039037946339510470914064879646284611545897186041682278341823000588096551771839492081730689633274141112912254043961836174186265968640 * 789056503437 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082E0LogY) * q11EdgeS002G029082E0LogP6) / ((1 : Rat) - (q11EdgeS002G029082E0LogY ^ 2))))) + ((q11EdgeS002G029082E0LogUp - q11EdgeS002G029082E0LogDown) / q11EdgeS002G029082E0LogDown)) = N3.frac (-724826158755031105786685079819711408763043501411504099396632019221839619925611028481424262634196972505021012848040947598978915341470099659979078471258743609446903) (2184636250294437224858706481693039037946339510470914064879646284611545897186041682278341823000588096551771839492081730689633274141112912254043961836174186265968640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G029082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2184636250294437224858706481693039037946339510470914064879646284611545897186041682278341823000588096551771839492081730689633274141112912254043961836174186265968640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (208343148259586069570418022317222503466257048651782423484768513165621366232494514682611639308985528617074188183983014172519042410002986169247051414124888064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-724826158755031105786685079819711408763043501411504099396632019221839619925611028481424262634196972505021012848040947598978915341470099659979078471258743609446903 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 2184636250294437224858706481693039037946339510470914064879646284611545897186041682278341823000588096551771839492081730689633274141112912254043961836174186265968640) * (208343148259586069570418022317222503466257048651782423484768513165621366232494514682611639308985528617074188183983014172519042410002986169247051414124888064000000000000000000000 : Int) = (364112588268937049285652508288679163193966279735930245427866310725310962638972438032634844047024482510983236651702397235272938940965925460160887937350628288659972173255169725881 : Int) * 2184636250294437224858706481693039037946339510470914064879646284611545897186041682278341823000588096551771839492081730689633274141112912254043961836174186265968640 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082E0LogY) * q11EdgeS002G029082E0LogP6) / ((1 : Rat) - (q11EdgeS002G029082E0LogY ^ 2))))) + ((q11EdgeS002G029082E0LogUp - q11EdgeS002G029082E0LogDown) / q11EdgeS002G029082E0LogDown)) + ((q11EdgeS002G029082E0LogK : Rat) * L2.hi)) = N3.frac (364112588268937049285652508288679163193966279735930245427866310725310962638972438032634844047024482510983236651702397235272938940965925460160887937350628288659972173255169725881) (208343148259586069570418022317222503466257048651782423484768513165621366232494514682611639308985528617074188183983014172519042410002986169247051414124888064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (208343148259586069570418022317222503466257048651782423484768513165621366232494514682611639308985528617074188183983014172519042410002986169247051414124888064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1921570389547 : Int) * 208343148259586069570418022317222503466257048651782423484768513165621366232494514682611639308985528617074188183983014172519042410002986169247051414124888064000000000000000000000 ≤ (364112588213845704417441379308181590113883622068747453660704002820297018023799233889054134279703561196074088530321602086354266049202318229089583988667456128493733208649025530439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116704063523522676462799307982095769995226700421435082280622259465470012968895356575763727342486596574411193224898595095361599745736308385323049748960948248757502849166725873664 rfl
  have hInt115 : (364112588213845704417441379308181590113883622068747453660704002820297018023799233889054134279703561196074088530321602086354266049202318229089583988667456128493733208649025530439 : Int) * 1099511627776 < ((1921570389547 : Int)+1) * 208343148259586069570418022317222503466257048651782423484768513165621366232494514682611639308985528617074188183983014172519042410002986169247051414124888064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91639084736063393107618714335126733471030348230347341204146253700151353263599158106847911966498932042662994959084419077157442664266677783924001665163939815242497150833274126335 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082E0LogY) * q11EdgeS002G029082E0LogP6) / ((1 : Rat) - (q11EdgeS002G029082E0LogY ^ 2))))) + ((q11EdgeS002G029082E0LogK : Rat) * L2.lo))) = N3.frac (1921570389547) 1099511627776 := root129_rdn_cert (1921570389547 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (208343148259586069570418022317222503466257048651782423484768513165621366232494514682611639308985528617074188183983014172519042410002986169247051414124888064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1921570389839 : Int)-1) * 208343148259586069570418022317222503466257048651782423484768513165621366232494514682611639308985528617074188183983014172519042410002986169247051414124888064000000000000000000000 < (364112588268937049285652508288679163193966279735930245427866310725310962638972438032634844047024482510983236651702397235272938940965925460160887937350628288659972173255169725881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62422192399779054056728749369548197586743774801430597247779564077452035398965801436225093963469517498712934618615828357009108467600902073922081762246112358655957910574025670655 rfl
  have hInt119 : (364112588268937049285652508288679163193966279735930245427866310725310962638972438032634844047024482510983236651702397235272938940965925460160887937350628288659972173255169725881 : Int) * 1099511627776 ≤ (1921570389839 : Int) * 208343148259586069570418022317222503466257048651782423484768513165621366232494514682611639308985528617074188183983014172519042410002986169247051414124888064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145920955859807015513689272947674305879513273850351826236988949088169330833528713246386545345516011118361253565367185815509933942402084095324969651878775705344042089425974329344 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082E0LogY) * q11EdgeS002G029082E0LogP6) / ((1 : Rat) - (q11EdgeS002G029082E0LogY ^ 2))))) + ((q11EdgeS002G029082E0LogUp - q11EdgeS002G029082E0LogDown) / q11EdgeS002G029082E0LogDown)) + ((q11EdgeS002G029082E0LogK : Rat) * L2.hi))) = N3.frac (1921570389839) 1099511627776 := root129_rup_cert (1921570389839 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G029082E0LogPositive.lo = N3.frac (1921570389547) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G029082E0LogPositive.hi = N3.frac (1921570389839) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1921570389547 : Int) * 1099511627776 = (1921570389547 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082E0LogY) * q11EdgeS002G029082E0LogP6) / ((1 : Rat) - (q11EdgeS002G029082E0LogY ^ 2))))) + ((q11EdgeS002G029082E0LogK : Rat) * L2.lo))) = q11EdgeS002G029082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1921570389839 : Int) * 1099511627776 = (1921570389839 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G029082E0LogY * q11EdgeS002G029082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082E0LogY) * q11EdgeS002G029082E0LogP6) / ((1 : Rat) - (q11EdgeS002G029082E0LogY ^ 2))))) + ((q11EdgeS002G029082E0LogUp - q11EdgeS002G029082E0LogDown) / q11EdgeS002G029082E0LogDown)) + ((q11EdgeS002G029082E0LogK : Rat) * L2.hi))) = q11EdgeS002G029082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G029082E0LogValue : QI := ⟨((1921570389547 : Rat) / 1099511627776), ((1921570389839 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G029082E0LogValue_exact : logI q11EdgeS002G029082E0LogArgument = q11EdgeS002G029082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G029082E0LogArgument q11EdgeS002G029082E0LogK q11EdgeS002G029082E0LogPositive q11EdgeS002G029082E0LogValue q11EdgeS002G029082E0LogK_exact q11EdgeS002G029082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082E0LogArgument = N3.frac (2221223188140215716412236294037624027921) (386895728095051713413007314598025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (386895728095051713413007314598025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386895728095051713413007314598024999999 rfl
  have hInt7 : (0 : Int) * 386895728095051713413007314598025000000 < (2221223188140215716412236294037624027921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2221223188140215716412236294037624027920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G029082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082E0LogPositive.lo = N3.frac (1921570389547) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G029082E0LogPositive.hi = N3.frac (1921570389839) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G029082E0LogValue.lo = N3.frac (1921570389547) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G029082E0LogValue.hi = N3.frac (1921570389839) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1921570389547 : Int) * 1099511627776 = (1921570389547 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G029082E0LogPositive.lo = q11EdgeS002G029082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1921570389839 : Int) * 1099511627776 = (1921570389839 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G029082E0LogPositive.hi = q11EdgeS002G029082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G029082E0AtanMagnitude : Rat := ((46979210040720941161 : Rat) / 3765237321875000000)
def q11EdgeS002G029082E0AtanReduced : Rat := ((3765237321875000000 : Rat) / 46979210040720941161)
def q11EdgeS002G029082E0AtanRatio : Rat := ((3765237321875000000 : Rat) / 46979210040720941161)
def q11EdgeS002G029082E0AtanDown : Rat := ((88122431457 : Rat) / 1099511627776)
def q11EdgeS002G029082E0AtanUp : Rat := ((44061215729 : Rat) / 549755813888)
def q11EdgeS002G029082E0AtanIndex : Nat := 0
theorem q11EdgeS002G029082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G029082E0AtanArgument = q11EdgeS002G029082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G029082E0AtanArgument = N3.frac (46979210040720941161) (3765237321875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt5 : (0 : Int) * 3765237321875000000 ≤ (46979210040720941161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46979210040720941161 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G029082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G029082E0AtanMagnitude = N3.frac (46979210040720941161) (3765237321875000000) := rfl
  have hInt8 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (46979210040720941161 : Int) * 3765237321875000000 = (46979210040720941161 : Int) * 3765237321875000000 := rfl
  have hBridge11 : q11EdgeS002G029082E0AtanArgument = q11EdgeS002G029082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G029082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G029082E0AtanMagnitude = q11EdgeS002G029082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G029082E0AtanMagnitude = N3.frac (46979210040720941161) (3765237321875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt5 : (1 : Int) * 3765237321875000000 < (46979210040720941161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43213972718845941160 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G029082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46979210040720941161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (46979210040720941161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3765237321875000000 * (46979210040720941161 : Int) = (3765237321875000000 : Int) * 1 * (46979210040720941161 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G029082E0AtanMagnitude) = N3.frac (3765237321875000000) (46979210040720941161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G029082E0AtanReduced = N3.frac (3765237321875000000) (46979210040720941161) := rfl
  have hInt14 : (46979210040720941161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (46979210040720941161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3765237321875000000 : Int) * 46979210040720941161 = (3765237321875000000 : Int) * 46979210040720941161 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G029082E0AtanMagnitude) = q11EdgeS002G029082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G029082E0AtanIndex_exact : atIdx q11EdgeS002G029082E0AtanReduced = q11EdgeS002G029082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G029082E0AtanReduced = N3.frac (3765237321875000000) (46979210040720941161) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (46979210040720941161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46979210040720941160 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3765237321875000000 : Int) * 8 < (1 : Int) * 46979210040720941161 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16857311465720941160 rfl
  have hBridge13 : q11EdgeS002G029082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G029082E0AtanIndex]
theorem q11EdgeS002G029082E0AtanRatio_exact : (q11EdgeS002G029082E0AtanReduced - (q11EdgeS002G029082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G029082E0AtanReduced * ((q11EdgeS002G029082E0AtanIndex : Rat) / 4)) = q11EdgeS002G029082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G029082E0AtanReduced = N3.frac (3765237321875000000) (46979210040720941161) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G029082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G029082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G029082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G029082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (46979210040720941161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46979210040720941161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3765237321875000000 : Int) * 1 - (0 : Int) * 46979210040720941161) * (46979210040720941161 : Int) = (3765237321875000000 : Int) * 46979210040720941161 * 1 := rfl
  have hBridge16 : (q11EdgeS002G029082E0AtanReduced - ((q11EdgeS002G029082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (3765237321875000000) (46979210040720941161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (46979210040720941161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3765237321875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 46979210040720941161 * 1 := rfl
  have hBridge22 : (q11EdgeS002G029082E0AtanReduced * ((q11EdgeS002G029082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G029082E0AtanReduced * ((q11EdgeS002G029082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (46979210040720941161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46979210040720941161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3765237321875000000 : Int) * 1 * (46979210040720941161 : Int) = (3765237321875000000 : Int) * 46979210040720941161 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G029082E0AtanReduced - ((q11EdgeS002G029082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082E0AtanReduced * ((q11EdgeS002G029082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3765237321875000000) (46979210040720941161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G029082E0AtanRatio = N3.frac (3765237321875000000) (46979210040720941161) := rfl
  have hInt35 : (46979210040720941161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (46979210040720941161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3765237321875000000 : Int) * 46979210040720941161 = (3765237321875000000 : Int) * 46979210040720941161 := rfl
  have hBridge38 : ((q11EdgeS002G029082E0AtanReduced - ((q11EdgeS002G029082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082E0AtanReduced * ((q11EdgeS002G029082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G029082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G029082E0AtanDown_exact : rdn q11EdgeS002G029082E0AtanRatio = q11EdgeS002G029082E0AtanDown := by
  have hBridge1 : q11EdgeS002G029082E0AtanRatio = N3.frac (3765237321875000000) (46979210040720941161) := rfl
  have hInt2 : 0 < (46979210040720941161 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (88122431457 : Int) * 46979210040720941161 ≤ (3765237321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20290786075247498423 rfl
  have hInt4 : (3765237321875000000 : Int) * 1099511627776 < ((88122431457 : Int)+1) * 46979210040720941161 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26688423965473442737 rfl
  have hBridge5 : (rdn q11EdgeS002G029082E0AtanRatio) = N3.frac (88122431457) 1099511627776 := root129_rdn_cert (88122431457 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082E0AtanDown = N3.frac (88122431457) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88122431457 : Int) * 1099511627776 = (88122431457 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G029082E0AtanRatio) = q11EdgeS002G029082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G029082E0AtanUp_exact : rup q11EdgeS002G029082E0AtanRatio = q11EdgeS002G029082E0AtanUp := by
  have hBridge1 : q11EdgeS002G029082E0AtanRatio = N3.frac (3765237321875000000) (46979210040720941161) := rfl
  have hInt2 : 0 < (46979210040720941161 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((88122431458 : Int)-1) * 46979210040720941161 < (3765237321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20290786075247498422 rfl
  have hInt4 : (3765237321875000000 : Int) * 1099511627776 ≤ (88122431458 : Int) * 46979210040720941161 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26688423965473442738 rfl
  have hBridge5 : (rup q11EdgeS002G029082E0AtanRatio) = N3.frac (88122431458) 1099511627776 := root129_rup_cert (88122431458 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082E0AtanUp = N3.frac (44061215729) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88122431458 : Int) * 549755813888 = (44061215729 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G029082E0AtanRatio) = q11EdgeS002G029082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G029082E0AtanH0 : Rat := ((992045686605716909795818639785091990926683365855599549284519565974735585104355301796268746627199800183010053890472733556637 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G029082E0AtanH1 : Rat := ((819200028888646574542064485008790598414256323778755771771389395508791104574804261792934909293381481 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G029082E0AtanH2 : Rat := ((135426110165766731813809443343063972552616292377183212451253481186288547357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G029082E0AtanH3 : Rat := ((15996620672477098305885361849944340924346920027271 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G029082E0AtanH4 : Rat := ((13228293949427877953482295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G029082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082E0AtanP1 : Rat := ((7765562925893663142849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G029082E0AtanP2 : Rat := ((60303967556014150364892980359536752179836801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G029082E0AtanP3 : Rat := ((468294254737277780021359884939378493884295638338957932229570186049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G029082E0AtanP4 : Rat := ((3636568502996807259426823898260125641776043455509620067579268629139342675561978993913601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G029082E0AtanP5 : Rat := ((28240001544344625084749610265304877616871079915261584702276688139606863114767904412160967273833872712026989249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G029082E0AtanP6 : Rat := ((219299509019942412515336187679648911133156642328929826423476320893711085368019770649454745435988028411304203600751051658572474230401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G029082E0AtanH6_exact : hsum (-q11EdgeS002G029082E0AtanDown ^ 2) 6 0 = q11EdgeS002G029082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G029082E0AtanDown = N3.frac (88122431457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88122431457 : Int) * (88122431457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7765562925893663142849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanDown) = N3.frac (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082E0AtanDown ^ 2) = (q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanDown) := pow_two q11EdgeS002G029082E0AtanDown
  have hBridge8 : (q11EdgeS002G029082E0AtanDown ^ 2) = N3.frac (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082E0AtanDown ^ 2)) = N3.frac (-7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G029082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G029082E0AtanH5_exact : hsum (-q11EdgeS002G029082E0AtanDown ^ 2) 5 1 = q11EdgeS002G029082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G029082E0AtanDown = N3.frac (88122431457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88122431457 : Int) * (88122431457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7765562925893663142849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanDown) = N3.frac (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082E0AtanDown ^ 2) = (q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanDown) := pow_two q11EdgeS002G029082E0AtanDown
  have hBridge8 : (q11EdgeS002G029082E0AtanDown ^ 2) = N3.frac (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082E0AtanDown ^ 2)) = N3.frac (-7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7765562925893663142849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082E0AtanDown ^ 2)) * q11EdgeS002G029082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082E0AtanDown ^ 2)) * q11EdgeS002G029082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082E0AtanDown ^ 2)) * q11EdgeS002G029082E0AtanH6)) = q11EdgeS002G029082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082E0AtanDown ^ 2) 5 0 q11EdgeS002G029082E0AtanH6 q11EdgeS002G029082E0AtanH5 q11EdgeS002G029082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_96e74ae32bb9679a : q11EdgeS002G029082E0AtanH4 = N3.frac (13228293949427877953482295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G029082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082E0AtanH4_exact : hsum (-q11EdgeS002G029082E0AtanDown ^ 2) 4 2 = q11EdgeS002G029082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G029082E0AtanDown = N3.frac (88122431457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88122431457 : Int) * (88122431457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7765562925893663142849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanDown) = N3.frac (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082E0AtanDown ^ 2) = (q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanDown) := pow_two q11EdgeS002G029082E0AtanDown
  have hBridge8 : (q11EdgeS002G029082E0AtanDown ^ 2) = N3.frac (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082E0AtanDown ^ 2)) = N3.frac (-7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082E0AtanH4 = N3.frac (13228293949427877953482295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_96e74ae32bb9679a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7765562925893663142849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7765562925893663142849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082E0AtanDown ^ 2)) * q11EdgeS002G029082E0AtanH5) = N3.frac (-7765562925893663142849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7765562925893663142849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13228293949427877953482295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082E0AtanDown ^ 2)) * q11EdgeS002G029082E0AtanH5)) = N3.frac (13228293949427877953482295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13228293949427877953482295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13228293949427877953482295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082E0AtanDown ^ 2)) * q11EdgeS002G029082E0AtanH5)) = q11EdgeS002G029082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082E0AtanDown ^ 2) 4 1 q11EdgeS002G029082E0AtanH5 q11EdgeS002G029082E0AtanH4 q11EdgeS002G029082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_459bf4dd27fe707d : q11EdgeS002G029082E0AtanH3 = N3.frac (15996620672477098305885361849944340924346920027271) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G029082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082E0AtanH3_exact : hsum (-q11EdgeS002G029082E0AtanDown ^ 2) 3 3 = q11EdgeS002G029082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G029082E0AtanDown = N3.frac (88122431457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88122431457 : Int) * (88122431457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7765562925893663142849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanDown) = N3.frac (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082E0AtanDown ^ 2) = (q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanDown) := pow_two q11EdgeS002G029082E0AtanDown
  have hBridge8 : (q11EdgeS002G029082E0AtanDown ^ 2) = N3.frac (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082E0AtanDown ^ 2)) = N3.frac (-7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082E0AtanH3 = N3.frac (15996620672477098305885361849944340924346920027271) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_459bf4dd27fe707d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082E0AtanH4 = N3.frac (13228293949427877953482295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_96e74ae32bb9679a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7765562925893663142849 : Int) * (13228293949427877953482295 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-11413905451833399193595901419253184552619706495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082E0AtanDown ^ 2)) * q11EdgeS002G029082E0AtanH4) = N3.frac (-11413905451833399193595901419253184552619706495) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-11413905451833399193595901419253184552619706495 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15996620672477098305885361849944340924346920027271 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082E0AtanDown ^ 2)) * q11EdgeS002G029082E0AtanH4)) = N3.frac (15996620672477098305885361849944340924346920027271) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15996620672477098305885361849944340924346920027271 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15996620672477098305885361849944340924346920027271 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082E0AtanDown ^ 2)) * q11EdgeS002G029082E0AtanH4)) = q11EdgeS002G029082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082E0AtanDown ^ 2) 3 2 q11EdgeS002G029082E0AtanH4 q11EdgeS002G029082E0AtanH3 q11EdgeS002G029082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8296c9e1fae835fc : q11EdgeS002G029082E0AtanH2 = N3.frac (135426110165766731813809443343063972552616292377183212451253481186288547357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G029082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082E0AtanH2_exact : hsum (-q11EdgeS002G029082E0AtanDown ^ 2) 2 4 = q11EdgeS002G029082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G029082E0AtanDown = N3.frac (88122431457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88122431457 : Int) * (88122431457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7765562925893663142849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanDown) = N3.frac (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082E0AtanDown ^ 2) = (q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanDown) := pow_two q11EdgeS002G029082E0AtanDown
  have hBridge8 : (q11EdgeS002G029082E0AtanDown ^ 2) = N3.frac (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082E0AtanDown ^ 2)) = N3.frac (-7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082E0AtanH2 = N3.frac (135426110165766731813809443343063972552616292377183212451253481186288547357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8296c9e1fae835fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082E0AtanH3 = N3.frac (15996620672477098305885361849944340924346920027271) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_459bf4dd27fe707d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7765562925893663142849 : Int) * (15996620672477098305885361849944340924346920027271 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-124222764433772312820892842828150633219993536447889464822039262648635079 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082E0AtanDown ^ 2)) * q11EdgeS002G029082E0AtanH3) = N3.frac (-124222764433772312820892842828150633219993536447889464822039262648635079) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-124222764433772312820892842828150633219993536447889464822039262648635079 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135426110165766731813809443343063972552616292377183212451253481186288547357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082E0AtanDown ^ 2)) * q11EdgeS002G029082E0AtanH3)) = N3.frac (135426110165766731813809443343063972552616292377183212451253481186288547357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135426110165766731813809443343063972552616292377183212451253481186288547357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135426110165766731813809443343063972552616292377183212451253481186288547357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082E0AtanDown ^ 2)) * q11EdgeS002G029082E0AtanH3)) = q11EdgeS002G029082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082E0AtanDown ^ 2) 2 3 q11EdgeS002G029082E0AtanH3 q11EdgeS002G029082E0AtanH2 q11EdgeS002G029082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4d6898958faee27a : q11EdgeS002G029082E0AtanH1 = N3.frac (819200028888646574542064485008790598414256323778755771771389395508791104574804261792934909293381481) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G029082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082E0AtanH1_exact : hsum (-q11EdgeS002G029082E0AtanDown ^ 2) 1 5 = q11EdgeS002G029082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G029082E0AtanDown = N3.frac (88122431457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88122431457 : Int) * (88122431457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7765562925893663142849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanDown) = N3.frac (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082E0AtanDown ^ 2) = (q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanDown) := pow_two q11EdgeS002G029082E0AtanDown
  have hBridge8 : (q11EdgeS002G029082E0AtanDown ^ 2) = N3.frac (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082E0AtanDown ^ 2)) = N3.frac (-7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082E0AtanH1 = N3.frac (819200028888646574542064485008790598414256323778755771771389395508791104574804261792934909293381481) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4d6898958faee27a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082E0AtanH2 = N3.frac (135426110165766731813809443343063972552616292377183212451253481186288547357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8296c9e1fae835fc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7765562925893663142849 : Int) * (135426110165766731813809443343063972552616292377183212451253481186288547357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1051659980301269060006290622162321902594972442851848219407207834254496616914116655301831392400093 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082E0AtanDown ^ 2)) * q11EdgeS002G029082E0AtanH2) = N3.frac (-1051659980301269060006290622162321902594972442851848219407207834254496616914116655301831392400093) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1051659980301269060006290622162321902594972442851848219407207834254496616914116655301831392400093 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819200028888646574542064485008790598414256323778755771771389395508791104574804261792934909293381481 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082E0AtanDown ^ 2)) * q11EdgeS002G029082E0AtanH2)) = N3.frac (819200028888646574542064485008790598414256323778755771771389395508791104574804261792934909293381481) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819200028888646574542064485008790598414256323778755771771389395508791104574804261792934909293381481 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819200028888646574542064485008790598414256323778755771771389395508791104574804261792934909293381481 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082E0AtanDown ^ 2)) * q11EdgeS002G029082E0AtanH2)) = q11EdgeS002G029082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082E0AtanDown ^ 2) 1 4 q11EdgeS002G029082E0AtanH2 q11EdgeS002G029082E0AtanH1 q11EdgeS002G029082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c1a17b1f3679917a : q11EdgeS002G029082E0AtanH0 = N3.frac (992045686605716909795818639785091990926683365855599549284519565974735585104355301796268746627199800183010053890472733556637) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G029082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082E0AtanH0_exact : hsum (-q11EdgeS002G029082E0AtanDown ^ 2) 0 6 = q11EdgeS002G029082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G029082E0AtanDown = N3.frac (88122431457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88122431457 : Int) * (88122431457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7765562925893663142849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanDown) = N3.frac (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082E0AtanDown ^ 2) = (q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanDown) := pow_two q11EdgeS002G029082E0AtanDown
  have hBridge8 : (q11EdgeS002G029082E0AtanDown ^ 2) = N3.frac (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082E0AtanDown ^ 2)) = N3.frac (-7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082E0AtanH0 = N3.frac (992045686605716909795818639785091990926683365855599549284519565974735585104355301796268746627199800183010053890472733556637) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c1a17b1f3679917a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082E0AtanH1 = N3.frac (819200028888646574542064485008790598414256323778755771771389395508791104574804261792934909293381481) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4d6898958faee27a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7765562925893663142849 : Int) * (819200028888646574542064485008790598414256323778755771771389395508791104574804261792934909293381481 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2120516457742897221710241436067580690253364383651503155284286293413749372128558136144714385653264919812667319035051393123 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082E0AtanDown ^ 2)) * q11EdgeS002G029082E0AtanH1) = N3.frac (-2120516457742897221710241436067580690253364383651503155284286293413749372128558136144714385653264919812667319035051393123) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2120516457742897221710241436067580690253364383651503155284286293413749372128558136144714385653264919812667319035051393123 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992045686605716909795818639785091990926683365855599549284519565974735585104355301796268746627199800183010053890472733556637 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082E0AtanDown ^ 2)) * q11EdgeS002G029082E0AtanH1)) = N3.frac (992045686605716909795818639785091990926683365855599549284519565974735585104355301796268746627199800183010053890472733556637) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992045686605716909795818639785091990926683365855599549284519565974735585104355301796268746627199800183010053890472733556637 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992045686605716909795818639785091990926683365855599549284519565974735585104355301796268746627199800183010053890472733556637 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082E0AtanDown ^ 2)) * q11EdgeS002G029082E0AtanH1)) = q11EdgeS002G029082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082E0AtanDown ^ 2) 0 5 q11EdgeS002G029082E0AtanH1 q11EdgeS002G029082E0AtanH0 q11EdgeS002G029082E0AtanH1_exact hBridge33
theorem q11EdgeS002G029082E0AtanP0_exact : (q11EdgeS002G029082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G029082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G029082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4d81cd5a35e9d799 : q11EdgeS002G029082E0AtanP1 = N3.frac (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G029082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082E0AtanP1_exact : (q11EdgeS002G029082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G029082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G029082E0AtanP1 = N3.frac (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4d81cd5a35e9d799
  have hBridge2 : q11EdgeS002G029082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082E0AtanDown = N3.frac (88122431457) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88122431457 : Int) * (88122431457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7765562925893663142849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanDown) = N3.frac (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082E0AtanDown ^ 2) = (q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanDown) := pow_two q11EdgeS002G029082E0AtanDown
  have hBridge10 : (q11EdgeS002G029082E0AtanDown ^ 2) = N3.frac (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7765562925893663142849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7765562925893663142849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082E0AtanP0 * (q11EdgeS002G029082E0AtanDown ^ 2)) = N3.frac (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7765562925893663142849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7765562925893663142849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082E0AtanP0 * (q11EdgeS002G029082E0AtanDown ^ 2)) = q11EdgeS002G029082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082E0AtanDown ^ 2) 0 q11EdgeS002G029082E0AtanP0 q11EdgeS002G029082E0AtanP1 q11EdgeS002G029082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e9baaea2c20b3c08 : q11EdgeS002G029082E0AtanP2 = N3.frac (60303967556014150364892980359536752179836801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G029082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082E0AtanP2_exact : (q11EdgeS002G029082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G029082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G029082E0AtanP2 = N3.frac (60303967556014150364892980359536752179836801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e9baaea2c20b3c08
  have hBridge2 : q11EdgeS002G029082E0AtanP1 = N3.frac (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4d81cd5a35e9d799
  have hBridge3 : q11EdgeS002G029082E0AtanDown = N3.frac (88122431457) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88122431457 : Int) * (88122431457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7765562925893663142849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanDown) = N3.frac (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082E0AtanDown ^ 2) = (q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanDown) := pow_two q11EdgeS002G029082E0AtanDown
  have hBridge10 : (q11EdgeS002G029082E0AtanDown ^ 2) = N3.frac (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7765562925893663142849 : Int) * (7765562925893663142849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (60303967556014150364892980359536752179836801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082E0AtanP1 * (q11EdgeS002G029082E0AtanDown ^ 2)) = N3.frac (60303967556014150364892980359536752179836801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60303967556014150364892980359536752179836801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (60303967556014150364892980359536752179836801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082E0AtanP1 * (q11EdgeS002G029082E0AtanDown ^ 2)) = q11EdgeS002G029082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082E0AtanDown ^ 2) 1 q11EdgeS002G029082E0AtanP1 q11EdgeS002G029082E0AtanP2 q11EdgeS002G029082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_35653a9b83bb6b26 : q11EdgeS002G029082E0AtanP3 = N3.frac (468294254737277780021359884939378493884295638338957932229570186049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G029082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082E0AtanP3_exact : (q11EdgeS002G029082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G029082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G029082E0AtanP3 = N3.frac (468294254737277780021359884939378493884295638338957932229570186049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_35653a9b83bb6b26
  have hBridge2 : q11EdgeS002G029082E0AtanP2 = N3.frac (60303967556014150364892980359536752179836801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e9baaea2c20b3c08
  have hBridge3 : q11EdgeS002G029082E0AtanDown = N3.frac (88122431457) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88122431457 : Int) * (88122431457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7765562925893663142849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanDown) = N3.frac (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082E0AtanDown ^ 2) = (q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanDown) := pow_two q11EdgeS002G029082E0AtanDown
  have hBridge10 : (q11EdgeS002G029082E0AtanDown ^ 2) = N3.frac (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60303967556014150364892980359536752179836801 : Int) * (7765562925893663142849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (468294254737277780021359884939378493884295638338957932229570186049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082E0AtanP2 * (q11EdgeS002G029082E0AtanDown ^ 2)) = N3.frac (468294254737277780021359884939378493884295638338957932229570186049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (468294254737277780021359884939378493884295638338957932229570186049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (468294254737277780021359884939378493884295638338957932229570186049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082E0AtanP2 * (q11EdgeS002G029082E0AtanDown ^ 2)) = q11EdgeS002G029082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082E0AtanDown ^ 2) 2 q11EdgeS002G029082E0AtanP2 q11EdgeS002G029082E0AtanP3 q11EdgeS002G029082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8478bfac75a2a50b : q11EdgeS002G029082E0AtanP4 = N3.frac (3636568502996807259426823898260125641776043455509620067579268629139342675561978993913601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G029082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082E0AtanP4_exact : (q11EdgeS002G029082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G029082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G029082E0AtanP4 = N3.frac (3636568502996807259426823898260125641776043455509620067579268629139342675561978993913601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8478bfac75a2a50b
  have hBridge2 : q11EdgeS002G029082E0AtanP3 = N3.frac (468294254737277780021359884939378493884295638338957932229570186049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_35653a9b83bb6b26
  have hBridge3 : q11EdgeS002G029082E0AtanDown = N3.frac (88122431457) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88122431457 : Int) * (88122431457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7765562925893663142849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanDown) = N3.frac (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082E0AtanDown ^ 2) = (q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanDown) := pow_two q11EdgeS002G029082E0AtanDown
  have hBridge10 : (q11EdgeS002G029082E0AtanDown ^ 2) = N3.frac (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (468294254737277780021359884939378493884295638338957932229570186049 : Int) * (7765562925893663142849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3636568502996807259426823898260125641776043455509620067579268629139342675561978993913601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082E0AtanP3 * (q11EdgeS002G029082E0AtanDown ^ 2)) = N3.frac (3636568502996807259426823898260125641776043455509620067579268629139342675561978993913601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3636568502996807259426823898260125641776043455509620067579268629139342675561978993913601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3636568502996807259426823898260125641776043455509620067579268629139342675561978993913601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082E0AtanP3 * (q11EdgeS002G029082E0AtanDown ^ 2)) = q11EdgeS002G029082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082E0AtanDown ^ 2) 3 q11EdgeS002G029082E0AtanP3 q11EdgeS002G029082E0AtanP4 q11EdgeS002G029082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4ba0cfefc58f7eae : q11EdgeS002G029082E0AtanP5 = N3.frac (28240001544344625084749610265304877616871079915261584702276688139606863114767904412160967273833872712026989249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G029082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082E0AtanP5_exact : (q11EdgeS002G029082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G029082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G029082E0AtanP5 = N3.frac (28240001544344625084749610265304877616871079915261584702276688139606863114767904412160967273833872712026989249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4ba0cfefc58f7eae
  have hBridge2 : q11EdgeS002G029082E0AtanP4 = N3.frac (3636568502996807259426823898260125641776043455509620067579268629139342675561978993913601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8478bfac75a2a50b
  have hBridge3 : q11EdgeS002G029082E0AtanDown = N3.frac (88122431457) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88122431457 : Int) * (88122431457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7765562925893663142849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanDown) = N3.frac (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082E0AtanDown ^ 2) = (q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanDown) := pow_two q11EdgeS002G029082E0AtanDown
  have hBridge10 : (q11EdgeS002G029082E0AtanDown ^ 2) = N3.frac (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3636568502996807259426823898260125641776043455509620067579268629139342675561978993913601 : Int) * (7765562925893663142849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (28240001544344625084749610265304877616871079915261584702276688139606863114767904412160967273833872712026989249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082E0AtanP4 * (q11EdgeS002G029082E0AtanDown ^ 2)) = N3.frac (28240001544344625084749610265304877616871079915261584702276688139606863114767904412160967273833872712026989249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28240001544344625084749610265304877616871079915261584702276688139606863114767904412160967273833872712026989249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (28240001544344625084749610265304877616871079915261584702276688139606863114767904412160967273833872712026989249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082E0AtanP4 * (q11EdgeS002G029082E0AtanDown ^ 2)) = q11EdgeS002G029082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082E0AtanDown ^ 2) 4 q11EdgeS002G029082E0AtanP4 q11EdgeS002G029082E0AtanP5 q11EdgeS002G029082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9e35040cc3638465 : q11EdgeS002G029082E0AtanP6 = N3.frac (219299509019942412515336187679648911133156642328929826423476320893711085368019770649454745435988028411304203600751051658572474230401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G029082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082E0AtanP6_exact : (q11EdgeS002G029082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G029082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G029082E0AtanP6 = N3.frac (219299509019942412515336187679648911133156642328929826423476320893711085368019770649454745435988028411304203600751051658572474230401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9e35040cc3638465
  have hBridge2 : q11EdgeS002G029082E0AtanP5 = N3.frac (28240001544344625084749610265304877616871079915261584702276688139606863114767904412160967273833872712026989249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4ba0cfefc58f7eae
  have hBridge3 : q11EdgeS002G029082E0AtanDown = N3.frac (88122431457) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88122431457 : Int) * (88122431457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7765562925893663142849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanDown) = N3.frac (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082E0AtanDown ^ 2) = (q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanDown) := pow_two q11EdgeS002G029082E0AtanDown
  have hBridge10 : (q11EdgeS002G029082E0AtanDown ^ 2) = N3.frac (7765562925893663142849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28240001544344625084749610265304877616871079915261584702276688139606863114767904412160967273833872712026989249 : Int) * (7765562925893663142849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (219299509019942412515336187679648911133156642328929826423476320893711085368019770649454745435988028411304203600751051658572474230401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082E0AtanP5 * (q11EdgeS002G029082E0AtanDown ^ 2)) = N3.frac (219299509019942412515336187679648911133156642328929826423476320893711085368019770649454745435988028411304203600751051658572474230401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (219299509019942412515336187679648911133156642328929826423476320893711085368019770649454745435988028411304203600751051658572474230401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (219299509019942412515336187679648911133156642328929826423476320893711085368019770649454745435988028411304203600751051658572474230401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082E0AtanP5 * (q11EdgeS002G029082E0AtanDown ^ 2)) = q11EdgeS002G029082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082E0AtanDown ^ 2) 5 q11EdgeS002G029082E0AtanP5 q11EdgeS002G029082E0AtanP6 q11EdgeS002G029082E0AtanP5_exact hBridge19
def q11EdgeS002G029082E0AtanSeries : QI := ⟨((1373919065576214045853273539502108181445645835951755955372155966477919062821732439510659590034029469701913149722443121880026605841720379300665843606486590652447 : Rat) / (5005 * 2 ^ 520)), ((1373919065591853277756188246614112662428523919204792459412112677133246560993306011379371599349082937373603838841831411417219299020312593897591344740874628661217 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G029082E0AtanShifted : QI := ⟨((1373919065576214045853273539502108181445645835951755955372155966477919062821732439510659590034029469701913149722443121880026605841720379300665843606486590652447 : Rat) / (5005 * 2 ^ 520)), ((1373919065591853277756188246614112662428523919204792459412112677133246560993306011379371599349082937373603838841831411417219299020312593897591344740874628661217 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G029082E0AtanPositive : QI := ⟨((488491750785605665394735678142545205353367390421065661300931248803735188381881762819169090076047737033340669940098159282447033791258551431566175557019148463675256161012749923 : Rat) / (95462799072265625 * 2 ^ 520)), ((488491750785903960072256630135236030530399653547468371961313338797180977854588019607456655658271946609449110656329786549451926393699921801155313397466278524147264532918888861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G029082E0AtanValue : QI := ⟨((409793589079 : Rat) / 274877906944), ((819587178159 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_6be6ee419dc474cd : q11EdgeS002G029082E0AtanSeries.lo = N3.frac (1373919065576214045853273539502108181445645835951755955372155966477919062821732439510659590034029469701913149722443121880026605841720379300665843606486590652447) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_708dc8cf18b5654f : q11EdgeS002G029082E0AtanSeries.hi = N3.frac (1373919065591853277756188246614112662428523919204792459412112677133246560993306011379371599349082937373603838841831411417219299020312593897591344740874628661217) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082E0AtanSeries_exact : atser q11EdgeS002G029082E0AtanRatio = q11EdgeS002G029082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G029082E0AtanRatio q11EdgeS002G029082E0AtanDown q11EdgeS002G029082E0AtanUp q11EdgeS002G029082E0AtanH0 q11EdgeS002G029082E0AtanP6 q11EdgeS002G029082E0AtanSeries
    q11EdgeS002G029082E0AtanDown_exact q11EdgeS002G029082E0AtanUp_exact q11EdgeS002G029082E0AtanH0_exact q11EdgeS002G029082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082E0AtanDown = N3.frac (88122431457) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G029082E0AtanUp = N3.frac (44061215729) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G029082E0AtanH0 = N3.frac (992045686605716909795818639785091990926683365855599549284519565974735585104355301796268746627199800183010053890472733556637) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c1a17b1f3679917a
  have hBridge7 : q11EdgeS002G029082E0AtanP6 = N3.frac (219299509019942412515336187679648911133156642328929826423476320893711085368019770649454745435988028411304203600751051658572474230401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9e35040cc3638465
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (88122431457 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88122431457 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G029082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (88122431457 : Int) * (992045686605716909795818639785091990926683365855599549284519565974735585104355301796268746627199800183010053890472733556637 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (87421478020124791367827879949664742180876320819952125441465168843784025992057340274716241603006714323471399529905059648172167859930109 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanH0) = N3.frac (87421478020124791367827879949664742180876320819952125441465168843784025992057340274716241603006714323471399529905059648172167859930109) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (88122431457 : Int) * (219299509019942412515336187679648911133156642328929826423476320893711085368019770649454745435988028411304203600751051658572474230401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (19325205952163628492969932160111549045156280413675383477165699543618592102704397858877436179106238614747723285783157143503219026835410948124257 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanP6) = N3.frac (19325205952163628492969932160111549045156280413675383477165699543618592102704397858877436179106238614747723285783157143503219026835410948124257) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (19325205952163628492969932160111549045156280413675383477165699543618592102704397858877436179106238614747723285783157143503219026835410948124257 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (19325205952163628492969932160111549045156280413675383477165699543618592102704397858877436179106238614747723285783157143503219026835410948124257 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanP6) / (13 : Rat)) = N3.frac (19325205952163628492969932160111549045156280413675383477165699543618592102704397858877436179106238614747723285783157143503219026835410948124257) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((87421478020124791367827879949664742180876320819952125441465168843784025992057340274716241603006714323471399529905059648172167859930109 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (19325205952163628492969932160111549045156280413675383477165699543618592102704397858877436179106238614747723285783157143503219026835410948124257 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1373919065576214045853273539502108181445645835951755955372155966477919062821732439510659590034029469701913149722443121880026605841720379300665843606486590652447 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanH0) - ((q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanP6) / (13 : Rat))) = N3.frac (1373919065576214045853273539502108181445645835951755955372155966477919062821732439510659590034029469701913149722443121880026605841720379300665843606486590652447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((87421478020124791367827879949664742180876320819952125441465168843784025992057340274716241603006714323471399529905059648172167859930109 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (19325205952163628492969932160111549045156280413675383477165699543618592102704397858877436179106238614747723285783157143503219026835410948124257 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1373919065576228926261856705496047768293409121844520725708074496523196480410381025826578672420380805327771061526176477626956658872720876779316506872916646330337 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanH0) + ((q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanP6) / (13 : Rat))) = N3.frac (1373919065576228926261856705496047768293409121844520725708074496523196480410381025826578672420380805327771061526176477626956658872720876779316506872916646330337) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((44061215729 : Int) * 1099511627776 - (88122431457 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G029082E0AtanUp - q11EdgeS002G029082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1373919065576228926261856705496047768293409121844520725708074496523196480410381025826578672420380805327771061526176477626956658872720876779316506872916646330337 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1373919065591853277756188246614112662428523919204792459412112677133246560993306011379371599349082937373603838841831411417219299020312593897591344740874628661217 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanH0) + ((q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G029082E0AtanUp - q11EdgeS002G029082E0AtanDown)) = N3.frac (1373919065591853277756188246614112662428523919204792459412112677133246560993306011379371599349082937373603838841831411417219299020312593897591344740874628661217) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G029082E0AtanSeries.lo = N3.frac (1373919065576214045853273539502108181445645835951755955372155966477919062821732439510659590034029469701913149722443121880026605841720379300665843606486590652447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6be6ee419dc474cd
  have hBridge52 : q11EdgeS002G029082E0AtanSeries.hi = N3.frac (1373919065591853277756188246614112662428523919204792459412112677133246560993306011379371599349082937373603838841831411417219299020312593897591344740874628661217) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_708dc8cf18b5654f
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1373919065576214045853273539502108181445645835951755955372155966477919062821732439510659590034029469701913149722443121880026605841720379300665843606486590652447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1373919065576214045853273539502108181445645835951755955372155966477919062821732439510659590034029469701913149722443121880026605841720379300665843606486590652447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanH0) - ((q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanP6) / (13 : Rat))) = q11EdgeS002G029082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1373919065591853277756188246614112662428523919204792459412112677133246560993306011379371599349082937373603838841831411417219299020312593897591344740874628661217 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1373919065591853277756188246614112662428523919204792459412112677133246560993306011379371599349082937373603838841831411417219299020312593897591344740874628661217 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanH0) + ((q11EdgeS002G029082E0AtanDown * q11EdgeS002G029082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G029082E0AtanUp - q11EdgeS002G029082E0AtanDown)) = q11EdgeS002G029082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3ea02f0f7b09cec6 : q11EdgeS002G029082E0AtanShifted.lo = N3.frac (1373919065576214045853273539502108181445645835951755955372155966477919062821732439510659590034029469701913149722443121880026605841720379300665843606486590652447) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4611e23d9da6ce68 : q11EdgeS002G029082E0AtanShifted.hi = N3.frac (1373919065591853277756188246614112662428523919204792459412112677133246560993306011379371599349082937373603838841831411417219299020312593897591344740874628661217) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082E0AtanShifted_exact : atanS q11EdgeS002G029082E0AtanReduced = q11EdgeS002G029082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G029082E0AtanReduced q11EdgeS002G029082E0AtanRatio q11EdgeS002G029082E0AtanIndex q11EdgeS002G029082E0AtanSeries q11EdgeS002G029082E0AtanShifted
    q11EdgeS002G029082E0AtanIndex_exact q11EdgeS002G029082E0AtanRatio_exact q11EdgeS002G029082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082E0AtanSeries.lo = N3.frac (1373919065576214045853273539502108181445645835951755955372155966477919062821732439510659590034029469701913149722443121880026605841720379300665843606486590652447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6be6ee419dc474cd
  have hBridge5 : q11EdgeS002G029082E0AtanSeries.hi = N3.frac (1373919065591853277756188246614112662428523919204792459412112677133246560993306011379371599349082937373603838841831411417219299020312593897591344740874628661217) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_708dc8cf18b5654f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1373919065576214045853273539502108181445645835951755955372155966477919062821732439510659590034029469701913149722443121880026605841720379300665843606486590652447 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1373919065576214045853273539502108181445645835951755955372155966477919062821732439510659590034029469701913149722443121880026605841720379300665843606486590652447 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G029082E0AtanSeries.lo) = N3.frac (1373919065576214045853273539502108181445645835951755955372155966477919062821732439510659590034029469701913149722443121880026605841720379300665843606486590652447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1373919065591853277756188246614112662428523919204792459412112677133246560993306011379371599349082937373603838841831411417219299020312593897591344740874628661217 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1373919065591853277756188246614112662428523919204792459412112677133246560993306011379371599349082937373603838841831411417219299020312593897591344740874628661217 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G029082E0AtanSeries.hi) = N3.frac (1373919065591853277756188246614112662428523919204792459412112677133246560993306011379371599349082937373603838841831411417219299020312593897591344740874628661217) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G029082E0AtanShifted.lo = N3.frac (1373919065576214045853273539502108181445645835951755955372155966477919062821732439510659590034029469701913149722443121880026605841720379300665843606486590652447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ea02f0f7b09cec6
  have hBridge17 : q11EdgeS002G029082E0AtanShifted.hi = N3.frac (1373919065591853277756188246614112662428523919204792459412112677133246560993306011379371599349082937373603838841831411417219299020312593897591344740874628661217) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4611e23d9da6ce68
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1373919065576214045853273539502108181445645835951755955372155966477919062821732439510659590034029469701913149722443121880026605841720379300665843606486590652447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1373919065576214045853273539502108181445645835951755955372155966477919062821732439510659590034029469701913149722443121880026605841720379300665843606486590652447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G029082E0AtanSeries.lo) = q11EdgeS002G029082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1373919065591853277756188246614112662428523919204792459412112677133246560993306011379371599349082937373603838841831411417219299020312593897591344740874628661217 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1373919065591853277756188246614112662428523919204792459412112677133246560993306011379371599349082937373603838841831411417219299020312593897591344740874628661217 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G029082E0AtanSeries.hi) = q11EdgeS002G029082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G029082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bf97fd60b89e45ce : q11EdgeS002G029082E0AtanPositive.lo = N3.frac (488491750785605665394735678142545205353367390421065661300931248803735188381881762819169090076047737033340669940098159282447033791258551431566175557019148463675256161012749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e32b802ec4197705 : q11EdgeS002G029082E0AtanPositive.hi = N3.frac (488491750785903960072256630135236030530399653547468371961313338797180977854588019607456655658271946609449110656329786549451926393699921801155313397466278524147264532918888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082E0AtanPositive_exact : atanP q11EdgeS002G029082E0AtanMagnitude = q11EdgeS002G029082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G029082E0AtanMagnitude q11EdgeS002G029082E0AtanReduced q11EdgeS002G029082E0AtanShifted q11EdgeS002G029082E0AtanPositive
    q11EdgeS002G029082E0AtanReduced_exact q11EdgeS002G029082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082E0AtanMagnitude = N3.frac (46979210040720941161) (3765237321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt7 : (1 : Int) * 3765237321875000000 < (46979210040720941161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43213972718845941160 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G029082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G029082E0AtanShifted.lo = N3.frac (1373919065576214045853273539502108181445645835951755955372155966477919062821732439510659590034029469701913149722443121880026605841720379300665843606486590652447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ea02f0f7b09cec6
  have hBridge24 : q11EdgeS002G029082E0AtanShifted.hi = N3.frac (1373919065591853277756188246614112662428523919204792459412112677133246560993306011379371599349082937373603838841831411417219299020312593897591344740874628661217) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4611e23d9da6ce68
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1373919065591853277756188246614112662428523919204792459412112677133246560993306011379371599349082937373603838841831411417219299020312593897591344740874628661217 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (488491750785605665394735678142545205353367390421065661300931248803735188381881762819169090076047737033340669940098159282447033791258551431566175557019148463675256161012749923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082E0AtanShifted.hi) = N3.frac (488491750785605665394735678142545205353367390421065661300931248803735188381881762819169090076047737033340669940098159282447033791258551431566175557019148463675256161012749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1373919065576214045853273539502108181445645835951755955372155966477919062821732439510659590034029469701913149722443121880026605841720379300665843606486590652447 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (488491750785903960072256630135236030530399653547468371961313338797180977854588019607456655658271946609449110656329786549451926393699921801155313397466278524147264532918888861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082E0AtanShifted.lo) = N3.frac (488491750785903960072256630135236030530399653547468371961313338797180977854588019607456655658271946609449110656329786549451926393699921801155313397466278524147264532918888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G029082E0AtanPositive.lo = N3.frac (488491750785605665394735678142545205353367390421065661300931248803735188381881762819169090076047737033340669940098159282447033791258551431566175557019148463675256161012749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf97fd60b89e45ce
  have hBridge46 : q11EdgeS002G029082E0AtanPositive.hi = N3.frac (488491750785903960072256630135236030530399653547468371961313338797180977854588019607456655658271946609449110656329786549451926393699921801155313397466278524147264532918888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e32b802ec4197705
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (488491750785605665394735678142545205353367390421065661300931248803735188381881762819169090076047737033340669940098159282447033791258551431566175557019148463675256161012749923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (488491750785605665394735678142545205353367390421065661300931248803735188381881762819169090076047737033340669940098159282447033791258551431566175557019148463675256161012749923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082E0AtanShifted.hi) = q11EdgeS002G029082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (488491750785903960072256630135236030530399653547468371961313338797180977854588019607456655658271946609449110656329786549451926393699921801155313397466278524147264532918888861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (488491750785903960072256630135236030530399653547468371961313338797180977854588019607456655658271946609449110656329786549451926393699921801155313397466278524147264532918888861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082E0AtanShifted.lo) = q11EdgeS002G029082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G029082E0AtanValue_exact : atanI q11EdgeS002G029082E0AtanArgument = q11EdgeS002G029082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G029082E0AtanArgument q11EdgeS002G029082E0AtanMagnitude q11EdgeS002G029082E0AtanPositive q11EdgeS002G029082E0AtanValue
    q11EdgeS002G029082E0AtanMagnitude_exact q11EdgeS002G029082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082E0AtanArgument = N3.frac (46979210040720941161) (3765237321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt7 : (0 : Int) * 3765237321875000000 ≤ (46979210040720941161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46979210040720941161 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G029082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082E0AtanPositive.lo = N3.frac (488491750785605665394735678142545205353367390421065661300931248803735188381881762819169090076047737033340669940098159282447033791258551431566175557019148463675256161012749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf97fd60b89e45ce
  have hBridge10 : q11EdgeS002G029082E0AtanPositive.hi = N3.frac (488491750785903960072256630135236030530399653547468371961313338797180977854588019607456655658271946609449110656329786549451926393699921801155313397466278524147264532918888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e32b802ec4197705
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1639174356316 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (488491750785605665394735678142545205353367390421065661300931248803735188381881762819169090076047737033340669940098159282447033791258551431566175557019148463675256161012749923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 262682442668874006662061839151177531220456989737273885799810400215255106992729347940682381349226975740445293305751673269293703883846403794302688491099027448901416527748661248 rfl
  have hInt13 : (488491750785605665394735678142545205353367390421065661300931248803735188381881762819169090076047737033340669940098159282447033791258551431566175557019148463675256161012749923 : Int) * 1099511627776 < ((1639174356316 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 64983957181529794526258449501265143916428879071636899627467065731167886027378575003132954892596030390358463775417089838728943496396724050335497120597510151098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G029082E0AtanPositive.lo) = N3.frac (1639174356316) 1099511627776 := root129_rdn_cert (1639174356316 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1639174356318 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (488491750785903960072256630135236030530399653547468371961313338797180977854588019607456655658271946609449110656329786549451926393699921801155313397466278524147264532918888861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 262994509256449127302381595198121855063758362423822783183034088617493239162532469888560886729362581006673337222438551627643023174650951228125847336561729727319828135344603135 rfl
  have hInt17 : (488491750785903960072256630135236030530399653547468371961313338797180977854588019607456655658271946609449110656329786549451926393699921801155313397466278524147264532918888861 : Int) * 1099511627776 ≤ (1639174356318 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 64671890593954673885938693454320820073127506385088002244243377328929753857575453055254449512460425124130419858730211480379624205592176616512338275134807872680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G029082E0AtanPositive.hi) = N3.frac (1639174356318) 1099511627776 := root129_rup_cert (1639174356318 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G029082E0AtanValue.lo = N3.frac (409793589079) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G029082E0AtanValue.hi = N3.frac (819587178159) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1639174356316 : Int) * 274877906944 = (409793589079 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G029082E0AtanPositive.lo) = q11EdgeS002G029082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1639174356318 : Int) * 549755813888 = (819587178159 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G029082E0AtanPositive.hi) = q11EdgeS002G029082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G029082E0 : EV := ⟨⟨((-4389726105 : Rat) / 274877906944), ((-8779452035 : Rat) / 549755813888)⟩, ⟨((1921570389547 : Rat) / 2199023255552), ((1921570389839 : Rat) / 2199023255552)⟩, ⟨((409793589079 : Rat) / 274877906944), ((819587178159 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G029082E0AtU_exact : edge q11EdgeS002G029082E0U q11EdgeS002G029082Y = q11EdgeS002G029082E0 := by
  refine q11Edge082_exact q11EdgeS002G029082E0U q11EdgeS002G029082Y q11EdgeS002G029082E0LogArgument q11EdgeS002G029082E0AtanArgument q11EdgeS002G029082E0LogValue q11EdgeS002G029082E0AtanValue q11EdgeS002G029082E0
    q11EdgeS002G029082E0LogArgument_exact q11EdgeS002G029082E0AtanArgument_exact q11EdgeS002G029082E0LogValue_exact q11EdgeS002G029082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082E0U = N3.frac (46979210040720941161) (19669665174960445000) := rfl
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
  have hInt18 : (0 : Int) * 19669665174960445000 ≤ (46979210040720941161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46979210040720941161 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G029082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3933933034992089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3933933034992088 rfl
  have hInt22 : (0 : Int) * 3933933034992089 ≤ (753047464375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 753047464375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G029082E0LogValue.lo = N3.frac (1921570389547) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G029082E0LogValue.hi = N3.frac (1921570389839) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1921570389547 : Int) * (2199023255552 : Int) = (1921570389547 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082E0LogValue.lo) = N3.frac (1921570389547) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1921570389839 : Int) * (2199023255552 : Int) = (1921570389839 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082E0LogValue.hi) = N3.frac (1921570389839) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G029082E0AtanValue.lo = N3.frac (409793589079) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G029082E0AtanValue.hi = N3.frac (819587178159) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1921570389547 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-277452866005 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082E0LogValue.lo) - (1 : Rat)) = N3.frac (-277452866005) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (8650810229731863487345328128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (46979210040720941161 : Int) * (-277452866005 : Int) * (8650810229731863487345328128000 : Int) = (-2606903293689779576308084426361 : Int) * 19669665174960445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082E0LogValue.lo) - (1 : Rat))) = N3.frac (-2606903293689779576308084426361) (8650810229731863487345328128000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (135168909839560366989770752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (753047464375000 : Int) * (409793589079 : Int) * (135168909839560366989770752 : Int) = (38574252896633955195078125 : Int) * 3933933034992089 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G029082Y * q11EdgeS002G029082E0AtanValue.lo) = N3.frac (38574252896633955195078125) (135168909839560366989770752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8650810229731863487345328128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (135168909839560366989770752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (8650810229731863487345328128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2606903293689779576308084426361 : Int) * 135168909839560366989770752 + (38574252896633955195078125 : Int) * 8650810229731863487345328128000) * (8650810229731863487345328128000 : Int) = (-138151108305206443823084426361 : Int) * 8650810229731863487345328128000 * 135168909839560366989770752 := rfl
  have hBridge57 : ((q11EdgeS002G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082E0AtanValue.lo)) = N3.frac (-138151108305206443823084426361) (8650810229731863487345328128000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1921570389839 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-277452865713 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082E0LogValue.hi) - (1 : Rat)) = N3.frac (-277452865713) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43254051148659317436726640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (46979210040720941161 : Int) * (-277452865713 : Int) * (43254051148659317436726640640000 : Int) = (-13034516454730968549649907312793 : Int) * 19669665174960445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082E0LogValue.hi) - (1 : Rat))) = N3.frac (-13034516454730968549649907312793) (43254051148659317436726640640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (270337819679120733979541504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (753047464375000 : Int) * (819587178159 : Int) * (270337819679120733979541504 : Int) = (77148505793362041323203125 : Int) * 3933933034992089 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G029082Y * q11EdgeS002G029082E0AtanValue.hi) = N3.frac (77148505793362041323203125) (270337819679120733979541504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43254051148659317436726640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (270337819679120733979541504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43254051148659317436726640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-13034516454730968549649907312793 : Int) * 270337819679120733979541504 + (77148505793362041323203125 : Int) * 43254051148659317436726640640000) * (43254051148659317436726640640000 : Int) = (-690755527793041937937407312793 : Int) * 43254051148659317436726640640000 * 270337819679120733979541504 := rfl
  have hBridge77 : ((q11EdgeS002G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082E0AtanValue.hi)) = N3.frac (-690755527793041937937407312793) (43254051148659317436726640640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8650810229731863487345328128000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-17558904420 : Int) * 8650810229731863487345328128000 ≤ (-138151108305206443823084426361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7704023539140637939831211556864 rfl
  have hInt80 : (-138151108305206443823084426361 : Int) * 1099511627776 < ((-17558904420 : Int)+1) * 8650810229731863487345328128000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946786690591225547514116571135 rfl
  have hBridge81 : (rdn ((q11EdgeS002G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082E0AtanValue.lo))) = N3.frac (-17558904420) 1099511627776 := root129_rdn_cert (-17558904420 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43254051148659317436726640640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-17558904070 : Int)-1) * 43254051148659317436726640640000 < (-690755527793041937937407312793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42438765103628412757692626501631 rfl
  have hInt84 : (-690755527793041937937407312793 : Int) * 1099511627776 ≤ (-17558904070 : Int) * 43254051148659317436726640640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 815286045030904679034014138368 rfl
  have hBridge85 : (rup ((q11EdgeS002G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082E0AtanValue.hi))) = N3.frac (-17558904070) 1099511627776 := root129_rup_cert (-17558904070 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G029082E0.g.lo = N3.frac (-4389726105) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-17558904420 : Int) * 274877906944 = (-4389726105 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082E0AtanValue.lo))) = q11EdgeS002G029082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G029082E0.g.hi = N3.frac (-8779452035) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-17558904070 : Int) * 549755813888 = (-8779452035 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082E0AtanValue.hi))) = q11EdgeS002G029082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G029082E0.l.lo = N3.frac (1921570389547) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1921570389547 : Int) * 2199023255552 = (1921570389547 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082E0LogValue.lo) = q11EdgeS002G029082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G029082E0.l.hi = N3.frac (1921570389839) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1921570389839 : Int) * 2199023255552 = (1921570389839 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082E0LogValue.hi) = q11EdgeS002G029082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G029082E0.a.lo = N3.frac (409793589079) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (409793589079 : Int) * 274877906944 = (409793589079 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G029082E0AtanValue.lo = q11EdgeS002G029082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G029082E0.a.hi = N3.frac (819587178159) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (819587178159 : Int) * 549755813888 = (819587178159 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G029082E0AtanValue.hi = q11EdgeS002G029082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G029082E0_exact : edge (q11EdgeS002G029082X) q11EdgeS002G029082Y = q11EdgeS002G029082E0 := by
  rw [q11EdgeS002G029082E0U_exact]
  exact q11EdgeS002G029082E0AtU_exact

end Li2Lean.P0.Q11Data
end
