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
def q11EdgeS002G029082P04U : Rat := ((32226961159500607411 : Rat) / 19669665174960445000)
def q11EdgeS002G029082P04LogArgument : Rat := ((1052754037666001156815175331477948122921 : Rat) / 386895728095051713413007314598025000000)
def q11EdgeS002G029082P04AtanArgument : Rat := ((32226961159500607411 : Rat) / 3765237321875000000)
theorem q11EdgeS002G029082P04U_exact : q11EdgeS002G029082X - pinnedEdge 4 = q11EdgeS002G029082P04U := by
  have hBridge1 : q11EdgeS002G029082X = N3.frac (46979210040720941161) (19669665174960445000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46979210040720941161 : Int) * 32 - (24 : Int) * 19669665174960445000) * (19669665174960445000 : Int) = (32226961159500607411 : Int) * 19669665174960445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G029082X - pinnedEdge 4) = N3.frac (32226961159500607411) (19669665174960445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G029082P04U = N3.frac (32226961159500607411) (19669665174960445000) := rfl
  have hInt9 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32226961159500607411 : Int) * 19669665174960445000 = (32226961159500607411 : Int) * 19669665174960445000 := rfl
  have hBridge12 : (q11EdgeS002G029082X - pinnedEdge 4) = q11EdgeS002G029082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G029082P04LogArgument_exact : q11EdgeS002G029082P04U ^ 2 + q11EdgeS002G029082Y ^ 2 = q11EdgeS002G029082P04LogArgument := by
  have hBridge1 : q11EdgeS002G029082P04U = N3.frac (32226961159500607411) (19669665174960445000) := rfl
  have hInt2 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32226961159500607411 : Int) * (32226961159500607411 : Int) * (386895728095051713413007314598025000000 : Int) = (1038577025575960734461659706477948122921 : Int) * 19669665174960445000 * 19669665174960445000 := rfl
  have hBridge6 : (q11EdgeS002G029082P04U * q11EdgeS002G029082P04U) = N3.frac (1038577025575960734461659706477948122921) (386895728095051713413007314598025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P04U ^ 2) = (q11EdgeS002G029082P04U * q11EdgeS002G029082P04U) := pow_two q11EdgeS002G029082P04U
  have hBridge8 : (q11EdgeS002G029082P04U ^ 2) = N3.frac (1038577025575960734461659706477948122921) (386895728095051713413007314598025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1038577025575960734461659706477948122921 : Int) * 15475829123802068536520292583921 + (567080483601616894140625000000 : Int) * 386895728095051713413007314598025000000) * (386895728095051713413007314598025000000 : Int) = (1052754037666001156815175331477948122921 : Int) * 386895728095051713413007314598025000000 * 15475829123802068536520292583921 := rfl
  have hBridge21 : ((q11EdgeS002G029082P04U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = N3.frac (1052754037666001156815175331477948122921) (386895728095051713413007314598025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G029082P04LogArgument = N3.frac (1052754037666001156815175331477948122921) (386895728095051713413007314598025000000) := rfl
  have hInt23 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1052754037666001156815175331477948122921 : Int) * 386895728095051713413007314598025000000 = (1052754037666001156815175331477948122921 : Int) * 386895728095051713413007314598025000000 := rfl
  have hBridge26 : ((q11EdgeS002G029082P04U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = q11EdgeS002G029082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G029082P04AtanArgument_exact : q11EdgeS002G029082P04U / q11EdgeS002G029082Y = q11EdgeS002G029082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G029082P04U = N3.frac (32226961159500607411) (19669665174960445000) := rfl
  have hBridge2 : q11EdgeS002G029082Y = N3.frac (753047464375000) (3933933034992089) := rfl
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (753047464375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32226961159500607411 : Int) * 3933933034992089 * (3765237321875000000 : Int) = (32226961159500607411 : Int) * 19669665174960445000 * (753047464375000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G029082P04U / q11EdgeS002G029082Y) = N3.frac (32226961159500607411) (3765237321875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G029082P04AtanArgument = N3.frac (32226961159500607411) (3765237321875000000) := rfl
  have hInt10 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (32226961159500607411 : Int) * 3765237321875000000 = (32226961159500607411 : Int) * 3765237321875000000 := rfl
  have hBridge13 : (q11EdgeS002G029082P04U / q11EdgeS002G029082Y) = q11EdgeS002G029082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G029082P04LogK : Int := 2
def q11EdgeS002G029082P04LogDown : Rat := ((373975215267 : Rat) / 549755813888)
def q11EdgeS002G029082P04LogUp : Rat := ((747950430535 : Rat) / 1099511627776)
def q11EdgeS002G029082P04LogY : Rat := ((-175780598621 : Rat) / 923731029155)
theorem q11EdgeS002G029082P04LogK_exact : logRed q11EdgeS002G029082P04LogArgument = q11EdgeS002G029082P04LogK := by
  have hBridge1 : q11EdgeS002G029082P04LogArgument = N3.frac (1052754037666001156815175331477948122921) (386895728095051713413007314598025000000) := rfl
  have hInt2 : (386895728095051713413007314598025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (44285775987498797143899485878507875481 : Int) * 1052754037666001156815175331477948122921 + (-120502828272524627011646197626643989742 : Int) * 386895728095051713413007314598025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G029082P04LogArgument.num = (1052754037666001156815175331477948122921 : Int) ∧ q11EdgeS002G029082P04LogArgument.den = (386895728095051713413007314598025000000 : Nat) := N3.canonical hInt2 (44285775987498797143899485878507875481) (-120502828272524627011646197626643989742) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1052754037666001156815175331477948122921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1052754037666001156815175331477948122921 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1052754037666001156815175331477948122921 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 386895728095051713413007314598025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (386895728095051713413007314598025000000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 386895728095051713413007314598025000000 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (773791456190103426826014629196050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1052754037666001156815175331477948122921 : Int) * 1 * (773791456190103426826014629196050000000 : Int) = (1052754037666001156815175331477948122921 : Int) * 386895728095051713413007314598025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G029082P04LogArgument / pow2z (1 : Int)) = N3.frac (1052754037666001156815175331477948122921) (773791456190103426826014629196050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (773791456190103426826014629196050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 773791456190103426826014629196049999999 rfl
  have hInt41 : (4 : Int) * 773791456190103426826014629196050000000 < (1052754037666001156815175331477948122921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63096288237589763141467477649644368762 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G029082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G029082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G029082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1052754037666001156815175331477948122921 : Int) - (Nat.log2 386895728095051713413007314598025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G029082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G029082P04LogDown_exact : rdn (q11EdgeS002G029082P04LogArgument / pow2z q11EdgeS002G029082P04LogK) = q11EdgeS002G029082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G029082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G029082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G029082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P04LogArgument = N3.frac (1052754037666001156815175331477948122921) (386895728095051713413007314598025000000) := rfl
  have hInt10 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1547582912380206853652029258392100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1052754037666001156815175331477948122921 : Int) * 1 * (1547582912380206853652029258392100000000 : Int) = (1052754037666001156815175331477948122921 : Int) * 386895728095051713413007314598025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P04LogArgument / pow2z q11EdgeS002G029082P04LogK) = N3.frac (1052754037666001156815175331477948122921) (1547582912380206853652029258392100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1547582912380206853652029258392100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (747950430534 : Int) * 1547582912380206853652029258392100000000 ≤ (1052754037666001156815175331477948122921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64032853539650655023184896971045853696 rfl
  have hInt18 : (1052754037666001156815175331477948122921 : Int) * 1099511627776 < ((747950430534 : Int)+1) * 1547582912380206853652029258392100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1483550058840556198628844361421054146303 rfl
  have hBridge19 : (rdn (q11EdgeS002G029082P04LogArgument / pow2z q11EdgeS002G029082P04LogK)) = N3.frac (747950430534) 1099511627776 := root129_rdn_cert (747950430534 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G029082P04LogDown = N3.frac (373975215267) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (747950430534 : Int) * 549755813888 = (373975215267 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G029082P04LogArgument / pow2z q11EdgeS002G029082P04LogK)) = q11EdgeS002G029082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G029082P04LogUp_exact : rup (q11EdgeS002G029082P04LogArgument / pow2z q11EdgeS002G029082P04LogK) = q11EdgeS002G029082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G029082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G029082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G029082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P04LogArgument = N3.frac (1052754037666001156815175331477948122921) (386895728095051713413007314598025000000) := rfl
  have hInt10 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1547582912380206853652029258392100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1052754037666001156815175331477948122921 : Int) * 1 * (1547582912380206853652029258392100000000 : Int) = (1052754037666001156815175331477948122921 : Int) * 386895728095051713413007314598025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P04LogArgument / pow2z q11EdgeS002G029082P04LogK) = N3.frac (1052754037666001156815175331477948122921) (1547582912380206853652029258392100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1547582912380206853652029258392100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((747950430535 : Int)-1) * 1547582912380206853652029258392100000000 < (1052754037666001156815175331477948122921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64032853539650655023184896971045853695 rfl
  have hInt18 : (1052754037666001156815175331477948122921 : Int) * 1099511627776 ≤ (747950430535 : Int) * 1547582912380206853652029258392100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1483550058840556198628844361421054146304 rfl
  have hBridge19 : (rup (q11EdgeS002G029082P04LogArgument / pow2z q11EdgeS002G029082P04LogK)) = N3.frac (747950430535) 1099511627776 := root129_rup_cert (747950430535 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G029082P04LogUp = N3.frac (747950430535) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (747950430535 : Int) * 1099511627776 = (747950430535 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G029082P04LogArgument / pow2z q11EdgeS002G029082P04LogK)) = q11EdgeS002G029082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G029082P04LogY_exact : logCoordinate q11EdgeS002G029082P04LogDown = q11EdgeS002G029082P04LogY := by
  have hBridge1 : q11EdgeS002G029082P04LogDown = N3.frac (373975215267) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((373975215267 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-175780598621 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G029082P04LogDown - (1 : Rat)) = N3.frac (-175780598621) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((373975215267 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (923731029155 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G029082P04LogDown + (1 : Rat)) = N3.frac (923731029155) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-175780598621 : Int) * 549755813888 * (923731029155 : Int) = (-175780598621 : Int) * 549755813888 * (923731029155 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G029082P04LogDown - (1 : Rat)) / (q11EdgeS002G029082P04LogDown + (1 : Rat))) = N3.frac (-175780598621) (923731029155) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G029082P04LogDown = ((q11EdgeS002G029082P04LogDown - (1 : Rat)) / (q11EdgeS002G029082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G029082P04LogDown = N3.frac (-175780598621) (923731029155) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G029082P04LogY = N3.frac (-175780598621) (923731029155) := rfl
  have hInt23 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-175780598621 : Int) * 923731029155 = (-175780598621 : Int) * 923731029155 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G029082P04LogDown = q11EdgeS002G029082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G029082P04LogH0 : Rat := ((317332749437033202032185262333280552782154005514518158905224057343514166241198582585592321553914474430364847879998206042588 : Rat) / 313464639843465267266416569605091102185715048989581126454307767565659331602435489349659202384665469516101272981143486328125)
def q11EdgeS002G029082P04LogH1 : Rat := ((125186325475771584367278400225553321492882955033789222062589454323664279537529331601091750076187943 : Rat) / 367364759496200848216809056325876772540795002877487562450316590664391111638575070312218411645703125)
def q11EdgeS002G029082P04LogH2 : Rat := ((88398383667244588240742060497140318304200689557744366549191609552336282848 : Rat) / 430532983200576807470332904982980054058168351622545519345687740634802078125)
def q11EdgeS002G029082P04LogH3 : Rat := ((74170700120912065956965288505474112876849241270303 : Rat) / 504562957747462063743562866524550042872665313533125)
def q11EdgeS002G029082P04LogH4 : Rat := ((9664158526125324024069044 : Rat) / 84474622408151790541388475)
def q11EdgeS002G029082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082P04LogP1 : Rat := ((30898818851557107101641 : Rat) / 853279014223755460014025)
def q11EdgeS002G029082P04LogP2 : Rat := ((954737006421340863029732175991680835504892881 : Rat) / 728085076114663872645833862228787940653196700625)
def q11EdgeS002G029082P04LogP3 : Rat := ((29500245812290925873756495546864409081849219689374555890808084317721 : Rat) / 621259716018148351328041709932150150156087087478420662836490246226265625)
def q11EdgeS002G029082P04LogP4 : Rat := ((911522751430383464326453296234964413978329225506894068680378862495974762886188091284480161 : Rat) / 530107878060895884872740341018581201357568546720761273377080217408933783028246854707385875390625)
def q11EdgeS002G029082P04LogP5 : Rat := ((28164976375520335599818111746472128874058378780972891540807209133979101776778936737693210865928581686300075044201 : Rat) / 452329927624048004713443823383969844423831239523205088678654787252033667535981947113505342546414818926553063464853515625)
def q11EdgeS002G029082P04LogP6 : Rat := ((870264502985588308921859634792387847881710983475837273376771371710183005578573843570697292961586054010102647199829064117926614074633841 : Rat) / 385963634746950335184184193753129996407245096950901239217434288138741202801405547961022464087007292870835268000910686232365992686383633056640625)
theorem q11EdgeS002G029082P04LogH6_exact : hsum (q11EdgeS002G029082P04LogY ^ 2) 6 0 = q11EdgeS002G029082P04LogH6 := by
  have hBridge1 : q11EdgeS002G029082P04LogY = N3.frac (-175780598621) (923731029155) := rfl
  have hInt2 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175780598621 : Int) * (-175780598621 : Int) * (853279014223755460014025 : Int) = (30898818851557107101641 : Int) * 923731029155 * 923731029155 := rfl
  have hBridge6 : (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogY) = N3.frac (30898818851557107101641) (853279014223755460014025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P04LogY ^ 2) = (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogY) := pow_two q11EdgeS002G029082P04LogY
  have hBridge8 : (q11EdgeS002G029082P04LogY ^ 2) = N3.frac (30898818851557107101641) (853279014223755460014025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G029082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G029082P04LogH5_exact : hsum (q11EdgeS002G029082P04LogY ^ 2) 5 1 = q11EdgeS002G029082P04LogH5 := by
  have hBridge1 : q11EdgeS002G029082P04LogY = N3.frac (-175780598621) (923731029155) := rfl
  have hInt2 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175780598621 : Int) * (-175780598621 : Int) * (853279014223755460014025 : Int) = (30898818851557107101641 : Int) * 923731029155 * 923731029155 := rfl
  have hBridge6 : (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogY) = N3.frac (30898818851557107101641) (853279014223755460014025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P04LogY ^ 2) = (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogY) := pow_two q11EdgeS002G029082P04LogY
  have hBridge8 : (q11EdgeS002G029082P04LogY ^ 2) = N3.frac (30898818851557107101641) (853279014223755460014025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30898818851557107101641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 853279014223755460014025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G029082P04LogY ^ 2) * q11EdgeS002G029082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082P04LogY ^ 2) * q11EdgeS002G029082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082P04LogY ^ 2) * q11EdgeS002G029082P04LogH6)) = q11EdgeS002G029082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P04LogY ^ 2) 5 0 q11EdgeS002G029082P04LogH6 q11EdgeS002G029082P04LogH5 q11EdgeS002G029082P04LogH6_exact hBridge32
theorem q11EdgeS002G029082P04LogH4_exact : hsum (q11EdgeS002G029082P04LogY ^ 2) 4 2 = q11EdgeS002G029082P04LogH4 := by
  have hBridge1 : q11EdgeS002G029082P04LogY = N3.frac (-175780598621) (923731029155) := rfl
  have hInt2 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175780598621 : Int) * (-175780598621 : Int) * (853279014223755460014025 : Int) = (30898818851557107101641 : Int) * 923731029155 * 923731029155 := rfl
  have hBridge6 : (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogY) = N3.frac (30898818851557107101641) (853279014223755460014025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P04LogY ^ 2) = (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogY) := pow_two q11EdgeS002G029082P04LogY
  have hBridge8 : (q11EdgeS002G029082P04LogY ^ 2) = N3.frac (30898818851557107101641) (853279014223755460014025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P04LogH4 = N3.frac (9664158526125324024069044) (84474622408151790541388475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9386069156461310060154275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30898818851557107101641 : Int) * (1 : Int) * (9386069156461310060154275 : Int) = (30898818851557107101641 : Int) * 853279014223755460014025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G029082P04LogY ^ 2) * q11EdgeS002G029082P04LogH5) = N3.frac (30898818851557107101641) (9386069156461310060154275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9386069156461310060154275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84474622408151790541388475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9386069156461310060154275 + (30898818851557107101641 : Int) * 9) * (84474622408151790541388475 : Int) = (9664158526125324024069044 : Int) * 9 * 9386069156461310060154275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082P04LogY ^ 2) * q11EdgeS002G029082P04LogH5)) = N3.frac (9664158526125324024069044) (84474622408151790541388475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84474622408151790541388475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84474622408151790541388475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9664158526125324024069044 : Int) * 84474622408151790541388475 = (9664158526125324024069044 : Int) * 84474622408151790541388475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082P04LogY ^ 2) * q11EdgeS002G029082P04LogH5)) = q11EdgeS002G029082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P04LogY ^ 2) 4 1 q11EdgeS002G029082P04LogH5 q11EdgeS002G029082P04LogH4 q11EdgeS002G029082P04LogH5_exact hBridge32
theorem q11EdgeS002G029082P04LogH3_exact : hsum (q11EdgeS002G029082P04LogY ^ 2) 3 3 = q11EdgeS002G029082P04LogH3 := by
  have hBridge1 : q11EdgeS002G029082P04LogY = N3.frac (-175780598621) (923731029155) := rfl
  have hInt2 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175780598621 : Int) * (-175780598621 : Int) * (853279014223755460014025 : Int) = (30898818851557107101641 : Int) * 923731029155 * 923731029155 := rfl
  have hBridge6 : (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogY) = N3.frac (30898818851557107101641) (853279014223755460014025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P04LogY ^ 2) = (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogY) := pow_two q11EdgeS002G029082P04LogY
  have hBridge8 : (q11EdgeS002G029082P04LogY ^ 2) = N3.frac (30898818851557107101641) (853279014223755460014025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P04LogH3 = N3.frac (74170700120912065956965288505474112876849241270303) (504562957747462063743562866524550042872665313533125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P04LogH4 = N3.frac (9664158526125324024069044) (84474622408151790541388475) := rfl
  have hInt19 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84474622408151790541388475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72080422535351723391937552360650006124666473361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30898818851557107101641 : Int) * (9664158526125324024069044 : Int) * (72080422535351723391937552360650006124666473361875 : Int) = (298611083651477509289676592117729536026109701204 : Int) * 853279014223755460014025 * 84474622408151790541388475 := rfl
  have hBridge23 : ((q11EdgeS002G029082P04LogY ^ 2) * q11EdgeS002G029082P04LogH4) = N3.frac (298611083651477509289676592117729536026109701204) (72080422535351723391937552360650006124666473361875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72080422535351723391937552360650006124666473361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (504562957747462063743562866524550042872665313533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72080422535351723391937552360650006124666473361875 + (298611083651477509289676592117729536026109701204 : Int) * 7) * (504562957747462063743562866524550042872665313533125 : Int) = (74170700120912065956965288505474112876849241270303 : Int) * 7 * 72080422535351723391937552360650006124666473361875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082P04LogY ^ 2) * q11EdgeS002G029082P04LogH4)) = N3.frac (74170700120912065956965288505474112876849241270303) (504562957747462063743562866524550042872665313533125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (504562957747462063743562866524550042872665313533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (504562957747462063743562866524550042872665313533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (74170700120912065956965288505474112876849241270303 : Int) * 504562957747462063743562866524550042872665313533125 = (74170700120912065956965288505474112876849241270303 : Int) * 504562957747462063743562866524550042872665313533125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082P04LogY ^ 2) * q11EdgeS002G029082P04LogH4)) = q11EdgeS002G029082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P04LogY ^ 2) 3 2 q11EdgeS002G029082P04LogH4 q11EdgeS002G029082P04LogH3 q11EdgeS002G029082P04LogH4_exact hBridge32
theorem q11EdgeS002G029082P04LogH2_exact : hsum (q11EdgeS002G029082P04LogY ^ 2) 2 4 = q11EdgeS002G029082P04LogH2 := by
  have hBridge1 : q11EdgeS002G029082P04LogY = N3.frac (-175780598621) (923731029155) := rfl
  have hInt2 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175780598621 : Int) * (-175780598621 : Int) * (853279014223755460014025 : Int) = (30898818851557107101641 : Int) * 923731029155 * 923731029155 := rfl
  have hBridge6 : (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogY) = N3.frac (30898818851557107101641) (853279014223755460014025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P04LogY ^ 2) = (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogY) := pow_two q11EdgeS002G029082P04LogY
  have hBridge8 : (q11EdgeS002G029082P04LogY ^ 2) = N3.frac (30898818851557107101641) (853279014223755460014025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P04LogH2 = N3.frac (88398383667244588240742060497140318304200689557744366549191609552336282848) (430532983200576807470332904982980054058168351622545519345687740634802078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P04LogH3 = N3.frac (74170700120912065956965288505474112876849241270303) (504562957747462063743562866524550042872665313533125) := rfl
  have hInt19 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (504562957747462063743562866524550042872665313533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (430532983200576807470332904982980054058168351622545519345687740634802078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30898818851557107101641 : Int) * (74170700120912065956965288505474112876849241270303 : Int) * (430532983200576807470332904982980054058168351622545519345687740634802078125 : Int) = (2291787027129226746675479500544307492567019233235262680054061425375867223 : Int) * 853279014223755460014025 * 504562957747462063743562866524550042872665313533125 := rfl
  have hBridge23 : ((q11EdgeS002G029082P04LogY ^ 2) * q11EdgeS002G029082P04LogH3) = N3.frac (2291787027129226746675479500544307492567019233235262680054061425375867223) (430532983200576807470332904982980054058168351622545519345687740634802078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (430532983200576807470332904982980054058168351622545519345687740634802078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (430532983200576807470332904982980054058168351622545519345687740634802078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 430532983200576807470332904982980054058168351622545519345687740634802078125 + (2291787027129226746675479500544307492567019233235262680054061425375867223 : Int) * 5) * (430532983200576807470332904982980054058168351622545519345687740634802078125 : Int) = (88398383667244588240742060497140318304200689557744366549191609552336282848 : Int) * 5 * 430532983200576807470332904982980054058168351622545519345687740634802078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082P04LogY ^ 2) * q11EdgeS002G029082P04LogH3)) = N3.frac (88398383667244588240742060497140318304200689557744366549191609552336282848) (430532983200576807470332904982980054058168351622545519345687740634802078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (430532983200576807470332904982980054058168351622545519345687740634802078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (430532983200576807470332904982980054058168351622545519345687740634802078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88398383667244588240742060497140318304200689557744366549191609552336282848 : Int) * 430532983200576807470332904982980054058168351622545519345687740634802078125 = (88398383667244588240742060497140318304200689557744366549191609552336282848 : Int) * 430532983200576807470332904982980054058168351622545519345687740634802078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082P04LogY ^ 2) * q11EdgeS002G029082P04LogH3)) = q11EdgeS002G029082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P04LogY ^ 2) 2 3 q11EdgeS002G029082P04LogH3 q11EdgeS002G029082P04LogH2 q11EdgeS002G029082P04LogH3_exact hBridge32
theorem q11EdgeS002G029082P04LogH1_exact : hsum (q11EdgeS002G029082P04LogY ^ 2) 1 5 = q11EdgeS002G029082P04LogH1 := by
  have hBridge1 : q11EdgeS002G029082P04LogY = N3.frac (-175780598621) (923731029155) := rfl
  have hInt2 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175780598621 : Int) * (-175780598621 : Int) * (853279014223755460014025 : Int) = (30898818851557107101641 : Int) * 923731029155 * 923731029155 := rfl
  have hBridge6 : (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogY) = N3.frac (30898818851557107101641) (853279014223755460014025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P04LogY ^ 2) = (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogY) := pow_two q11EdgeS002G029082P04LogY
  have hBridge8 : (q11EdgeS002G029082P04LogY ^ 2) = N3.frac (30898818851557107101641) (853279014223755460014025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P04LogH1 = N3.frac (125186325475771584367278400225553321492882955033789222062589454323664279537529331601091750076187943) (367364759496200848216809056325876772540795002877487562450316590664391111638575070312218411645703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P04LogH2 = N3.frac (88398383667244588240742060497140318304200689557744366549191609552336282848) (430532983200576807470332904982980054058168351622545519345687740634802078125) := rfl
  have hInt19 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (430532983200576807470332904982980054058168351622545519345687740634802078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (367364759496200848216809056325876772540795002877487562450316590664391111638575070312218411645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30898818851557107101641 : Int) * (88398383667244588240742060497140318304200689557744366549191609552336282848 : Int) * (367364759496200848216809056325876772540795002877487562450316590664391111638575070312218411645703125 : Int) = (2731405643704634961675381450261063979284620741293367912483924102200575658004308163685612860953568 : Int) * 853279014223755460014025 * 430532983200576807470332904982980054058168351622545519345687740634802078125 := rfl
  have hBridge23 : ((q11EdgeS002G029082P04LogY ^ 2) * q11EdgeS002G029082P04LogH2) = N3.frac (2731405643704634961675381450261063979284620741293367912483924102200575658004308163685612860953568) (367364759496200848216809056325876772540795002877487562450316590664391111638575070312218411645703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (367364759496200848216809056325876772540795002877487562450316590664391111638575070312218411645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (367364759496200848216809056325876772540795002877487562450316590664391111638575070312218411645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 367364759496200848216809056325876772540795002877487562450316590664391111638575070312218411645703125 + (2731405643704634961675381450261063979284620741293367912483924102200575658004308163685612860953568 : Int) * 3) * (367364759496200848216809056325876772540795002877487562450316590664391111638575070312218411645703125 : Int) = (125186325475771584367278400225553321492882955033789222062589454323664279537529331601091750076187943 : Int) * 3 * 367364759496200848216809056325876772540795002877487562450316590664391111638575070312218411645703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082P04LogY ^ 2) * q11EdgeS002G029082P04LogH2)) = N3.frac (125186325475771584367278400225553321492882955033789222062589454323664279537529331601091750076187943) (367364759496200848216809056325876772540795002877487562450316590664391111638575070312218411645703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (367364759496200848216809056325876772540795002877487562450316590664391111638575070312218411645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (367364759496200848216809056325876772540795002877487562450316590664391111638575070312218411645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (125186325475771584367278400225553321492882955033789222062589454323664279537529331601091750076187943 : Int) * 367364759496200848216809056325876772540795002877487562450316590664391111638575070312218411645703125 = (125186325475771584367278400225553321492882955033789222062589454323664279537529331601091750076187943 : Int) * 367364759496200848216809056325876772540795002877487562450316590664391111638575070312218411645703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082P04LogY ^ 2) * q11EdgeS002G029082P04LogH2)) = q11EdgeS002G029082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P04LogY ^ 2) 1 4 q11EdgeS002G029082P04LogH2 q11EdgeS002G029082P04LogH1 q11EdgeS002G029082P04LogH2_exact hBridge32
theorem q11EdgeS002G029082P04LogH0_exact : hsum (q11EdgeS002G029082P04LogY ^ 2) 0 6 = q11EdgeS002G029082P04LogH0 := by
  have hBridge1 : q11EdgeS002G029082P04LogY = N3.frac (-175780598621) (923731029155) := rfl
  have hInt2 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175780598621 : Int) * (-175780598621 : Int) * (853279014223755460014025 : Int) = (30898818851557107101641 : Int) * 923731029155 * 923731029155 := rfl
  have hBridge6 : (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogY) = N3.frac (30898818851557107101641) (853279014223755460014025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P04LogY ^ 2) = (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogY) := pow_two q11EdgeS002G029082P04LogY
  have hBridge8 : (q11EdgeS002G029082P04LogY ^ 2) = N3.frac (30898818851557107101641) (853279014223755460014025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P04LogH0 = N3.frac (317332749437033202032185262333280552782154005514518158905224057343514166241198582585592321553914474430364847879998206042588) (313464639843465267266416569605091102185715048989581126454307767565659331602435489349659202384665469516101272981143486328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P04LogH1 = N3.frac (125186325475771584367278400225553321492882955033789222062589454323664279537529331601091750076187943) (367364759496200848216809056325876772540795002877487562450316590664391111638575070312218411645703125) := rfl
  have hInt19 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (367364759496200848216809056325876772540795002877487562450316590664391111638575070312218411645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (313464639843465267266416569605091102185715048989581126454307767565659331602435489349659202384665469516101272981143486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30898818851557107101641 : Int) * (125186325475771584367278400225553321492882955033789222062589454323664279537529331601091750076187943 : Int) * (313464639843465267266416569605091102185715048989581126454307767565659331602435489349659202384665469516101272981143486328125 : Int) = (3868109593567934765768692728189450596438956524937032450916289777854834638763093235933119169249004914263574898854719714463 : Int) * 853279014223755460014025 * 367364759496200848216809056325876772540795002877487562450316590664391111638575070312218411645703125 := rfl
  have hBridge23 : ((q11EdgeS002G029082P04LogY ^ 2) * q11EdgeS002G029082P04LogH1) = N3.frac (3868109593567934765768692728189450596438956524937032450916289777854834638763093235933119169249004914263574898854719714463) (313464639843465267266416569605091102185715048989581126454307767565659331602435489349659202384665469516101272981143486328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (313464639843465267266416569605091102185715048989581126454307767565659331602435489349659202384665469516101272981143486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (313464639843465267266416569605091102185715048989581126454307767565659331602435489349659202384665469516101272981143486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 313464639843465267266416569605091102185715048989581126454307767565659331602435489349659202384665469516101272981143486328125 + (3868109593567934765768692728189450596438956524937032450916289777854834638763093235933119169249004914263574898854719714463 : Int) * 1) * (313464639843465267266416569605091102185715048989581126454307767565659331602435489349659202384665469516101272981143486328125 : Int) = (317332749437033202032185262333280552782154005514518158905224057343514166241198582585592321553914474430364847879998206042588 : Int) * 1 * 313464639843465267266416569605091102185715048989581126454307767565659331602435489349659202384665469516101272981143486328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082P04LogY ^ 2) * q11EdgeS002G029082P04LogH1)) = N3.frac (317332749437033202032185262333280552782154005514518158905224057343514166241198582585592321553914474430364847879998206042588) (313464639843465267266416569605091102185715048989581126454307767565659331602435489349659202384665469516101272981143486328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (313464639843465267266416569605091102185715048989581126454307767565659331602435489349659202384665469516101272981143486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (313464639843465267266416569605091102185715048989581126454307767565659331602435489349659202384665469516101272981143486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (317332749437033202032185262333280552782154005514518158905224057343514166241198582585592321553914474430364847879998206042588 : Int) * 313464639843465267266416569605091102185715048989581126454307767565659331602435489349659202384665469516101272981143486328125 = (317332749437033202032185262333280552782154005514518158905224057343514166241198582585592321553914474430364847879998206042588 : Int) * 313464639843465267266416569605091102185715048989581126454307767565659331602435489349659202384665469516101272981143486328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082P04LogY ^ 2) * q11EdgeS002G029082P04LogH1)) = q11EdgeS002G029082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P04LogY ^ 2) 0 5 q11EdgeS002G029082P04LogH1 q11EdgeS002G029082P04LogH0 q11EdgeS002G029082P04LogH1_exact hBridge32
theorem q11EdgeS002G029082P04LogP0_exact : (q11EdgeS002G029082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G029082P04LogP0 := by
  have hBridge1 : q11EdgeS002G029082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G029082P04LogP1_exact : (q11EdgeS002G029082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G029082P04LogP1 := by
  have hBridge1 : q11EdgeS002G029082P04LogP1 = N3.frac (30898818851557107101641) (853279014223755460014025) := rfl
  have hBridge2 : q11EdgeS002G029082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082P04LogY = N3.frac (-175780598621) (923731029155) := rfl
  have hInt4 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175780598621 : Int) * (-175780598621 : Int) * (853279014223755460014025 : Int) = (30898818851557107101641 : Int) * 923731029155 * 923731029155 := rfl
  have hBridge8 : (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogY) = N3.frac (30898818851557107101641) (853279014223755460014025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P04LogY ^ 2) = (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogY) := pow_two q11EdgeS002G029082P04LogY
  have hBridge10 : (q11EdgeS002G029082P04LogY ^ 2) = N3.frac (30898818851557107101641) (853279014223755460014025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30898818851557107101641 : Int) * (853279014223755460014025 : Int) = (30898818851557107101641 : Int) * 1 * 853279014223755460014025 := rfl
  have hBridge15 : (q11EdgeS002G029082P04LogP0 * (q11EdgeS002G029082P04LogY ^ 2)) = N3.frac (30898818851557107101641) (853279014223755460014025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30898818851557107101641 : Int) * 853279014223755460014025 = (30898818851557107101641 : Int) * 853279014223755460014025 := rfl
  have hBridge19 : (q11EdgeS002G029082P04LogP0 * (q11EdgeS002G029082P04LogY ^ 2)) = q11EdgeS002G029082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P04LogY ^ 2) 0 q11EdgeS002G029082P04LogP0 q11EdgeS002G029082P04LogP1 q11EdgeS002G029082P04LogP0_exact hBridge19
theorem q11EdgeS002G029082P04LogP2_exact : (q11EdgeS002G029082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G029082P04LogP2 := by
  have hBridge1 : q11EdgeS002G029082P04LogP2 = N3.frac (954737006421340863029732175991680835504892881) (728085076114663872645833862228787940653196700625) := rfl
  have hBridge2 : q11EdgeS002G029082P04LogP1 = N3.frac (30898818851557107101641) (853279014223755460014025) := rfl
  have hBridge3 : q11EdgeS002G029082P04LogY = N3.frac (-175780598621) (923731029155) := rfl
  have hInt4 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175780598621 : Int) * (-175780598621 : Int) * (853279014223755460014025 : Int) = (30898818851557107101641 : Int) * 923731029155 * 923731029155 := rfl
  have hBridge8 : (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogY) = N3.frac (30898818851557107101641) (853279014223755460014025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P04LogY ^ 2) = (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogY) := pow_two q11EdgeS002G029082P04LogY
  have hBridge10 : (q11EdgeS002G029082P04LogY ^ 2) = N3.frac (30898818851557107101641) (853279014223755460014025) := hBridge9.trans hBridge8
  have hInt11 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (728085076114663872645833862228787940653196700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30898818851557107101641 : Int) * (30898818851557107101641 : Int) * (728085076114663872645833862228787940653196700625 : Int) = (954737006421340863029732175991680835504892881 : Int) * 853279014223755460014025 * 853279014223755460014025 := rfl
  have hBridge15 : (q11EdgeS002G029082P04LogP1 * (q11EdgeS002G029082P04LogY ^ 2)) = N3.frac (954737006421340863029732175991680835504892881) (728085076114663872645833862228787940653196700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (728085076114663872645833862228787940653196700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (728085076114663872645833862228787940653196700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (954737006421340863029732175991680835504892881 : Int) * 728085076114663872645833862228787940653196700625 = (954737006421340863029732175991680835504892881 : Int) * 728085076114663872645833862228787940653196700625 := rfl
  have hBridge19 : (q11EdgeS002G029082P04LogP1 * (q11EdgeS002G029082P04LogY ^ 2)) = q11EdgeS002G029082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P04LogY ^ 2) 1 q11EdgeS002G029082P04LogP1 q11EdgeS002G029082P04LogP2 q11EdgeS002G029082P04LogP1_exact hBridge19
theorem q11EdgeS002G029082P04LogP3_exact : (q11EdgeS002G029082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G029082P04LogP3 := by
  have hBridge1 : q11EdgeS002G029082P04LogP3 = N3.frac (29500245812290925873756495546864409081849219689374555890808084317721) (621259716018148351328041709932150150156087087478420662836490246226265625) := rfl
  have hBridge2 : q11EdgeS002G029082P04LogP2 = N3.frac (954737006421340863029732175991680835504892881) (728085076114663872645833862228787940653196700625) := rfl
  have hBridge3 : q11EdgeS002G029082P04LogY = N3.frac (-175780598621) (923731029155) := rfl
  have hInt4 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175780598621 : Int) * (-175780598621 : Int) * (853279014223755460014025 : Int) = (30898818851557107101641 : Int) * 923731029155 * 923731029155 := rfl
  have hBridge8 : (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogY) = N3.frac (30898818851557107101641) (853279014223755460014025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P04LogY ^ 2) = (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogY) := pow_two q11EdgeS002G029082P04LogY
  have hBridge10 : (q11EdgeS002G029082P04LogY ^ 2) = N3.frac (30898818851557107101641) (853279014223755460014025) := hBridge9.trans hBridge8
  have hInt11 : (728085076114663872645833862228787940653196700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (621259716018148351328041709932150150156087087478420662836490246226265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (954737006421340863029732175991680835504892881 : Int) * (30898818851557107101641 : Int) * (621259716018148351328041709932150150156087087478420662836490246226265625 : Int) = (29500245812290925873756495546864409081849219689374555890808084317721 : Int) * 728085076114663872645833862228787940653196700625 * 853279014223755460014025 := rfl
  have hBridge15 : (q11EdgeS002G029082P04LogP2 * (q11EdgeS002G029082P04LogY ^ 2)) = N3.frac (29500245812290925873756495546864409081849219689374555890808084317721) (621259716018148351328041709932150150156087087478420662836490246226265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (621259716018148351328041709932150150156087087478420662836490246226265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (621259716018148351328041709932150150156087087478420662836490246226265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29500245812290925873756495546864409081849219689374555890808084317721 : Int) * 621259716018148351328041709932150150156087087478420662836490246226265625 = (29500245812290925873756495546864409081849219689374555890808084317721 : Int) * 621259716018148351328041709932150150156087087478420662836490246226265625 := rfl
  have hBridge19 : (q11EdgeS002G029082P04LogP2 * (q11EdgeS002G029082P04LogY ^ 2)) = q11EdgeS002G029082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P04LogY ^ 2) 2 q11EdgeS002G029082P04LogP2 q11EdgeS002G029082P04LogP3 q11EdgeS002G029082P04LogP2_exact hBridge19
theorem q11EdgeS002G029082P04LogP4_exact : (q11EdgeS002G029082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G029082P04LogP4 := by
  have hBridge1 : q11EdgeS002G029082P04LogP4 = N3.frac (911522751430383464326453296234964413978329225506894068680378862495974762886188091284480161) (530107878060895884872740341018581201357568546720761273377080217408933783028246854707385875390625) := rfl
  have hBridge2 : q11EdgeS002G029082P04LogP3 = N3.frac (29500245812290925873756495546864409081849219689374555890808084317721) (621259716018148351328041709932150150156087087478420662836490246226265625) := rfl
  have hBridge3 : q11EdgeS002G029082P04LogY = N3.frac (-175780598621) (923731029155) := rfl
  have hInt4 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175780598621 : Int) * (-175780598621 : Int) * (853279014223755460014025 : Int) = (30898818851557107101641 : Int) * 923731029155 * 923731029155 := rfl
  have hBridge8 : (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogY) = N3.frac (30898818851557107101641) (853279014223755460014025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P04LogY ^ 2) = (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogY) := pow_two q11EdgeS002G029082P04LogY
  have hBridge10 : (q11EdgeS002G029082P04LogY ^ 2) = N3.frac (30898818851557107101641) (853279014223755460014025) := hBridge9.trans hBridge8
  have hInt11 : (621259716018148351328041709932150150156087087478420662836490246226265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (530107878060895884872740341018581201357568546720761273377080217408933783028246854707385875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29500245812290925873756495546864409081849219689374555890808084317721 : Int) * (30898818851557107101641 : Int) * (530107878060895884872740341018581201357568546720761273377080217408933783028246854707385875390625 : Int) = (911522751430383464326453296234964413978329225506894068680378862495974762886188091284480161 : Int) * 621259716018148351328041709932150150156087087478420662836490246226265625 * 853279014223755460014025 := rfl
  have hBridge15 : (q11EdgeS002G029082P04LogP3 * (q11EdgeS002G029082P04LogY ^ 2)) = N3.frac (911522751430383464326453296234964413978329225506894068680378862495974762886188091284480161) (530107878060895884872740341018581201357568546720761273377080217408933783028246854707385875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (530107878060895884872740341018581201357568546720761273377080217408933783028246854707385875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (530107878060895884872740341018581201357568546720761273377080217408933783028246854707385875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (911522751430383464326453296234964413978329225506894068680378862495974762886188091284480161 : Int) * 530107878060895884872740341018581201357568546720761273377080217408933783028246854707385875390625 = (911522751430383464326453296234964413978329225506894068680378862495974762886188091284480161 : Int) * 530107878060895884872740341018581201357568546720761273377080217408933783028246854707385875390625 := rfl
  have hBridge19 : (q11EdgeS002G029082P04LogP3 * (q11EdgeS002G029082P04LogY ^ 2)) = q11EdgeS002G029082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P04LogY ^ 2) 3 q11EdgeS002G029082P04LogP3 q11EdgeS002G029082P04LogP4 q11EdgeS002G029082P04LogP3_exact hBridge19
theorem q11EdgeS002G029082P04LogP5_exact : (q11EdgeS002G029082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G029082P04LogP5 := by
  have hBridge1 : q11EdgeS002G029082P04LogP5 = N3.frac (28164976375520335599818111746472128874058378780972891540807209133979101776778936737693210865928581686300075044201) (452329927624048004713443823383969844423831239523205088678654787252033667535981947113505342546414818926553063464853515625) := rfl
  have hBridge2 : q11EdgeS002G029082P04LogP4 = N3.frac (911522751430383464326453296234964413978329225506894068680378862495974762886188091284480161) (530107878060895884872740341018581201357568546720761273377080217408933783028246854707385875390625) := rfl
  have hBridge3 : q11EdgeS002G029082P04LogY = N3.frac (-175780598621) (923731029155) := rfl
  have hInt4 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175780598621 : Int) * (-175780598621 : Int) * (853279014223755460014025 : Int) = (30898818851557107101641 : Int) * 923731029155 * 923731029155 := rfl
  have hBridge8 : (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogY) = N3.frac (30898818851557107101641) (853279014223755460014025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P04LogY ^ 2) = (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogY) := pow_two q11EdgeS002G029082P04LogY
  have hBridge10 : (q11EdgeS002G029082P04LogY ^ 2) = N3.frac (30898818851557107101641) (853279014223755460014025) := hBridge9.trans hBridge8
  have hInt11 : (530107878060895884872740341018581201357568546720761273377080217408933783028246854707385875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (452329927624048004713443823383969844423831239523205088678654787252033667535981947113505342546414818926553063464853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (911522751430383464326453296234964413978329225506894068680378862495974762886188091284480161 : Int) * (30898818851557107101641 : Int) * (452329927624048004713443823383969844423831239523205088678654787252033667535981947113505342546414818926553063464853515625 : Int) = (28164976375520335599818111746472128874058378780972891540807209133979101776778936737693210865928581686300075044201 : Int) * 530107878060895884872740341018581201357568546720761273377080217408933783028246854707385875390625 * 853279014223755460014025 := rfl
  have hBridge15 : (q11EdgeS002G029082P04LogP4 * (q11EdgeS002G029082P04LogY ^ 2)) = N3.frac (28164976375520335599818111746472128874058378780972891540807209133979101776778936737693210865928581686300075044201) (452329927624048004713443823383969844423831239523205088678654787252033667535981947113505342546414818926553063464853515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (452329927624048004713443823383969844423831239523205088678654787252033667535981947113505342546414818926553063464853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (452329927624048004713443823383969844423831239523205088678654787252033667535981947113505342546414818926553063464853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28164976375520335599818111746472128874058378780972891540807209133979101776778936737693210865928581686300075044201 : Int) * 452329927624048004713443823383969844423831239523205088678654787252033667535981947113505342546414818926553063464853515625 = (28164976375520335599818111746472128874058378780972891540807209133979101776778936737693210865928581686300075044201 : Int) * 452329927624048004713443823383969844423831239523205088678654787252033667535981947113505342546414818926553063464853515625 := rfl
  have hBridge19 : (q11EdgeS002G029082P04LogP4 * (q11EdgeS002G029082P04LogY ^ 2)) = q11EdgeS002G029082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P04LogY ^ 2) 4 q11EdgeS002G029082P04LogP4 q11EdgeS002G029082P04LogP5 q11EdgeS002G029082P04LogP4_exact hBridge19
theorem q11EdgeS002G029082P04LogP6_exact : (q11EdgeS002G029082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G029082P04LogP6 := by
  have hBridge1 : q11EdgeS002G029082P04LogP6 = N3.frac (870264502985588308921859634792387847881710983475837273376771371710183005578573843570697292961586054010102647199829064117926614074633841) (385963634746950335184184193753129996407245096950901239217434288138741202801405547961022464087007292870835268000910686232365992686383633056640625) := rfl
  have hBridge2 : q11EdgeS002G029082P04LogP5 = N3.frac (28164976375520335599818111746472128874058378780972891540807209133979101776778936737693210865928581686300075044201) (452329927624048004713443823383969844423831239523205088678654787252033667535981947113505342546414818926553063464853515625) := rfl
  have hBridge3 : q11EdgeS002G029082P04LogY = N3.frac (-175780598621) (923731029155) := rfl
  have hInt4 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175780598621 : Int) * (-175780598621 : Int) * (853279014223755460014025 : Int) = (30898818851557107101641 : Int) * 923731029155 * 923731029155 := rfl
  have hBridge8 : (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogY) = N3.frac (30898818851557107101641) (853279014223755460014025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P04LogY ^ 2) = (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogY) := pow_two q11EdgeS002G029082P04LogY
  have hBridge10 : (q11EdgeS002G029082P04LogY ^ 2) = N3.frac (30898818851557107101641) (853279014223755460014025) := hBridge9.trans hBridge8
  have hInt11 : (452329927624048004713443823383969844423831239523205088678654787252033667535981947113505342546414818926553063464853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (385963634746950335184184193753129996407245096950901239217434288138741202801405547961022464087007292870835268000910686232365992686383633056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28164976375520335599818111746472128874058378780972891540807209133979101776778936737693210865928581686300075044201 : Int) * (30898818851557107101641 : Int) * (385963634746950335184184193753129996407245096950901239217434288138741202801405547961022464087007292870835268000910686232365992686383633056640625 : Int) = (870264502985588308921859634792387847881710983475837273376771371710183005578573843570697292961586054010102647199829064117926614074633841 : Int) * 452329927624048004713443823383969844423831239523205088678654787252033667535981947113505342546414818926553063464853515625 * 853279014223755460014025 := rfl
  have hBridge15 : (q11EdgeS002G029082P04LogP5 * (q11EdgeS002G029082P04LogY ^ 2)) = N3.frac (870264502985588308921859634792387847881710983475837273376771371710183005578573843570697292961586054010102647199829064117926614074633841) (385963634746950335184184193753129996407245096950901239217434288138741202801405547961022464087007292870835268000910686232365992686383633056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (385963634746950335184184193753129996407245096950901239217434288138741202801405547961022464087007292870835268000910686232365992686383633056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (385963634746950335184184193753129996407245096950901239217434288138741202801405547961022464087007292870835268000910686232365992686383633056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (870264502985588308921859634792387847881710983475837273376771371710183005578573843570697292961586054010102647199829064117926614074633841 : Int) * 385963634746950335184184193753129996407245096950901239217434288138741202801405547961022464087007292870835268000910686232365992686383633056640625 = (870264502985588308921859634792387847881710983475837273376771371710183005578573843570697292961586054010102647199829064117926614074633841 : Int) * 385963634746950335184184193753129996407245096950901239217434288138741202801405547961022464087007292870835268000910686232365992686383633056640625 := rfl
  have hBridge19 : (q11EdgeS002G029082P04LogP5 * (q11EdgeS002G029082P04LogY ^ 2)) = q11EdgeS002G029082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P04LogY ^ 2) 5 q11EdgeS002G029082P04LogP5 q11EdgeS002G029082P04LogP6 q11EdgeS002G029082P04LogP5_exact hBridge19
def q11EdgeS002G029082P04LogPositive : QI := ⟨((1100621784089 : Rat) / 1099511627776), ((1100621786049 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G029082P04LogPositive_exact : logPos q11EdgeS002G029082P04LogArgument q11EdgeS002G029082P04LogK = q11EdgeS002G029082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G029082P04LogArgument q11EdgeS002G029082P04LogK q11EdgeS002G029082P04LogDown q11EdgeS002G029082P04LogUp q11EdgeS002G029082P04LogY q11EdgeS002G029082P04LogH0 q11EdgeS002G029082P04LogP6 q11EdgeS002G029082P04LogPositive
    q11EdgeS002G029082P04LogDown_exact q11EdgeS002G029082P04LogUp_exact q11EdgeS002G029082P04LogY_exact q11EdgeS002G029082P04LogH0_exact q11EdgeS002G029082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P04LogDown = N3.frac (373975215267) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G029082P04LogUp = N3.frac (747950430535) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G029082P04LogY = N3.frac (-175780598621) (923731029155) := rfl
  have hBridge7 : q11EdgeS002G029082P04LogH0 = N3.frac (317332749437033202032185262333280552782154005514518158905224057343514166241198582585592321553914474430364847879998206042588) (313464639843465267266416569605091102185715048989581126454307767565659331602435489349659202384665469516101272981143486328125) := rfl
  have hBridge8 : q11EdgeS002G029082P04LogP6 = N3.frac (870264502985588308921859634792387847881710983475837273376771371710183005578573843570697292961586054010102647199829064117926614074633841) (385963634746950335184184193753129996407245096950901239217434288138741202801405547961022464087007292870835268000910686232365992686383633056640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (373975215267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 373975215266 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G029082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (923731029155 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 923731029154 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-175780598621 : Int) * 1 < (0 : Int) * 923731029155 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175780598620 rfl
  have hBridge16 : q11EdgeS002G029082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G029082P04LogY) = N3.frac (175780598621) (923731029155) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-175780598621) (923731029155))
  have hInt18 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (313464639843465267266416569605091102185715048989581126454307767565659331602435489349659202384665469516101272981143486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (289557014366305589433504111410255495749543832142717016812001910216537023417247149881456736667303464346499508734077267534603578271484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-175780598621 : Int) * (317332749437033202032185262333280552782154005514518158905224057343514166241198582585592321553914474430364847879998206042588 : Int) * (289557014366305589433504111410255495749543832142717016812001910216537023417247149881456736667303464346499508734077267534603578271484375 : Int) = (-55780940658089496999469959121717978778784818095154937078735086803973351173671596319432124252608207241206130939781687430572218060071148 : Int) * 923731029155 * 313464639843465267266416569605091102185715048989581126454307767565659331602435489349659202384665469516101272981143486328125 := rfl
  have hBridge22 : (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogH0) = N3.frac (-55780940658089496999469959121717978778784818095154937078735086803973351173671596319432124252608207241206130939781687430572218060071148) (289557014366305589433504111410255495749543832142717016812001910216537023417247149881456736667303464346499508734077267534603578271484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (289557014366305589433504111410255495749543832142717016812001910216537023417247149881456736667303464346499508734077267534603578271484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (289557014366305589433504111410255495749543832142717016812001910216537023417247149881456736667303464346499508734077267534603578271484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-55780940658089496999469959121717978778784818095154937078735086803973351173671596319432124252608207241206130939781687430572218060071148 : Int) * (289557014366305589433504111410255495749543832142717016812001910216537023417247149881456736667303464346499508734077267534603578271484375 : Int) = (-111561881316178993998939918243435957557569636190309874157470173607946702347343192638864248505216414482412261879563374861144436120142296 : Int) * 1 * 289557014366305589433504111410255495749543832142717016812001910216537023417247149881456736667303464346499508734077267534603578271484375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogH0)) = N3.frac (-111561881316178993998939918243435957557569636190309874157470173607946702347343192638864248505216414482412261879563374861144436120142296) (289557014366305589433504111410255495749543832142717016812001910216537023417247149881456736667303464346499508734077267534603578271484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (385963634746950335184184193753129996407245096950901239217434288138741202801405547961022464087007292870835268000910686232365992686383633056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (356526585541204951117358671774662693583765965904783754207085421800984220689944915898561992577165274107567156594951467670660727894816356518558522938232421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (175780598621 : Int) * (870264502985588308921859634792387847881710983475837273376771371710183005578573843570697292961586054010102647199829064117926614074633841 : Int) * (356526585541204951117358671774662693583765965904783754207085421800984220689944915898561992577165274107567156594951467670660727894816356518558522938232421875 : Int) = (152975615293413754678143561716342374954653043473093315203353297795471273242062692674309982291171806531501080906442722299523331559386780542364533261 : Int) * 923731029155 * 385963634746950335184184193753129996407245096950901239217434288138741202801405547961022464087007292870835268000910686232365992686383633056640625 := rfl
  have hBridge32 : ((-q11EdgeS002G029082P04LogY) * q11EdgeS002G029082P04LogP6) = N3.frac (152975615293413754678143561716342374954653043473093315203353297795471273242062692674309982291171806531501080906442722299523331559386780542364533261) (356526585541204951117358671774662693583765965904783754207085421800984220689944915898561992577165274107567156594951467670660727894816356518558522938232421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (923731029155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-175780598621 : Int) * (-175780598621 : Int) * (853279014223755460014025 : Int) = (30898818851557107101641 : Int) * 923731029155 * 923731029155 := rfl
  have hBridge37 : (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogY) = N3.frac (30898818851557107101641) (853279014223755460014025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G029082P04LogY ^ 2) = (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogY) := pow_two q11EdgeS002G029082P04LogY
  have hBridge39 : (q11EdgeS002G029082P04LogY ^ 2) = N3.frac (30898818851557107101641) (853279014223755460014025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 853279014223755460014025 - (30898818851557107101641 : Int) * 1) * (853279014223755460014025 : Int) = (822380195372198352912384 : Int) * 1 * 853279014223755460014025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G029082P04LogY ^ 2)) = N3.frac (822380195372198352912384) (853279014223755460014025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (356526585541204951117358671774662693583765965904783754207085421800984220689944915898561992577165274107567156594951467670660727894816356518558522938232421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (853279014223755460014025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (343616095304405246593479801422790537310463541761086085750228155078978841288663595377483883290934328250737602454911319702920971054077910130150604800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (822380195372198352912384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (152975615293413754678143561716342374954653043473093315203353297795471273242062692674309982291171806531501080906442722299523331559386780542364533261 : Int) * 853279014223755460014025 * (343616095304405246593479801422790537310463541761086085750228155078978841288663595377483883290934328250737602454911319702920971054077910130150604800000000000 : Int) = (152975615293413754678143561716342374954653043473093315203353297795471273242062692674309982291171806531501080906442722299523331559386780542364533261 : Int) * 356526585541204951117358671774662693583765965904783754207085421800984220689944915898561992577165274107567156594951467670660727894816356518558522938232421875 * (822380195372198352912384 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G029082P04LogY) * q11EdgeS002G029082P04LogP6) / ((1 : Rat) - (q11EdgeS002G029082P04LogY ^ 2))) = N3.frac (152975615293413754678143561716342374954653043473093315203353297795471273242062692674309982291171806531501080906442722299523331559386780542364533261) (343616095304405246593479801422790537310463541761086085750228155078978841288663595377483883290934328250737602454911319702920971054077910130150604800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (343616095304405246593479801422790537310463541761086085750228155078978841288663595377483883290934328250737602454911319702920971054077910130150604800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (171808047652202623296739900711395268655231770880543042875114077539489420644331797688741941645467164125368801227455659851460485527038955065075302400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (152975615293413754678143561716342374954653043473093315203353297795471273242062692674309982291171806531501080906442722299523331559386780542364533261 : Int) * (171808047652202623296739900711395268655231770880543042875114077539489420644331797688741941645467164125368801227455659851460485527038955065075302400000000000 : Int) = (152975615293413754678143561716342374954653043473093315203353297795471273242062692674309982291171806531501080906442722299523331559386780542364533261 : Int) * 1 * 343616095304405246593479801422790537310463541761086085750228155078978841288663595377483883290934328250737602454911319702920971054077910130150604800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G029082P04LogY) * q11EdgeS002G029082P04LogP6) / ((1 : Rat) - (q11EdgeS002G029082P04LogY ^ 2)))) = N3.frac (152975615293413754678143561716342374954653043473093315203353297795471273242062692674309982291171806531501080906442722299523331559386780542364533261) (171808047652202623296739900711395268655231770880543042875114077539489420644331797688741941645467164125368801227455659851460485527038955065075302400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G029082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G029082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G029082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G029082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((747950430535 : Int) * 549755813888 - (373975215267 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G029082P04LogUp - q11EdgeS002G029082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (747950430534 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (373975215267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (747950430534 : Int) = (1 : Int) * 1099511627776 * (373975215267 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G029082P04LogUp - q11EdgeS002G029082P04LogDown) / q11EdgeS002G029082P04LogDown) = N3.frac (1) (747950430534) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (289557014366305589433504111410255495749543832142717016812001910216537023417247149881456736667303464346499508734077267534603578271484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (171808047652202623296739900711395268655231770880543042875114077539489420644331797688741941645467164125368801227455659851460485527038955065075302400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7937531801531761196309383412866461411871707814681088580830270382324411233768129053219877704020582982592038616708451485137474431349199724006478970880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-111561881316178993998939918243435957557569636190309874157470173607946702347343192638864248505216414482412261879563374861144436120142296 : Int) * 171808047652202623296739900711395268655231770880543042875114077539489420644331797688741941645467164125368801227455659851460485527038955065075302400000000000 - (152975615293413754678143561716342374954653043473093315203353297795471273242062692674309982291171806531501080906442722299523331559386780542364533261 : Int) * 289557014366305589433504111410255495749543832142717016812001910216537023417247149881456736667303464346499508734077267534603578271484375) * (7937531801531761196309383412866461411871707814681088580830270382324411233768129053219877704020582982592038616708451485137474431349199724006478970880000000000 : Int) = (-3058209398830449633670406392281062645433558980350121536307720847561073489995305360079971642130804827759622507648434761226093738412891350691147987115111456447 : Int) * 289557014366305589433504111410255495749543832142717016812001910216537023417247149881456736667303464346499508734077267534603578271484375 * 171808047652202623296739900711395268655231770880543042875114077539489420644331797688741941645467164125368801227455659851460485527038955065075302400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082P04LogY) * q11EdgeS002G029082P04LogP6) / ((1 : Rat) - (q11EdgeS002G029082P04LogY ^ 2))))) = N3.frac (-3058209398830449633670406392281062645433558980350121536307720847561073489995305360079971642130804827759622507648434761226093738412891350691147987115111456447) (7937531801531761196309383412866461411871707814681088580830270382324411233768129053219877704020582982592038616708451485137474431349199724006478970880000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G029082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7937531801531761196309383412866461411871707814681088580830270382324411233768129053219877704020582982592038616708451485137474431349199724006478970880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (387574794996668027163544111956370186126548233138725028360853046011934142273834426426751841016630028446876885581467357672728243718222642773753856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3058209398830449633670406392281062645433558980350121536307720847561073489995305360079971642130804827759622507648434761226093738412891350691147987115111456447 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 7937531801531761196309383412866461411871707814681088580830270382324411233768129053219877704020582982592038616708451485137474431349199724006478970880000000000) * (387574794996668027163544111956370186126548233138725028360853046011934142273834426426751841016630028446876885581467357672728243718222642773753856000000000000000000000 : Int) = (387966122013810433343364431801469130378799950930419188513541268646146670980416023734383600679661232770757254582282269178753122864217969321293844831187232464707552029 : Int) * 7937531801531761196309383412866461411871707814681088580830270382324411233768129053219877704020582982592038616708451485137474431349199724006478970880000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082P04LogY) * q11EdgeS002G029082P04LogP6) / ((1 : Rat) - (q11EdgeS002G029082P04LogY ^ 2))))) + ((q11EdgeS002G029082P04LogK : Rat) * L2.lo)) = N3.frac (387966122013810433343364431801469130378799950930419188513541268646146670980416023734383600679661232770757254582282269178753122864217969321293844831187232464707552029) (387574794996668027163544111956370186126548233138725028360853046011934142273834426426751841016630028446876885581467357672728243718222642773753856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (289557014366305589433504111410255495749543832142717016812001910216537023417247149881456736667303464346499508734077267534603578271484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (171808047652202623296739900711395268655231770880543042875114077539489420644331797688741941645467164125368801227455659851460485527038955065075302400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (39687659007658805981546917064332307059358539073405442904151351911622056168840645266099388520102914912960193083542257425687372156745998620032394854400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-111561881316178993998939918243435957557569636190309874157470173607946702347343192638864248505216414482412261879563374861144436120142296 : Int) * 171808047652202623296739900711395268655231770880543042875114077539489420644331797688741941645467164125368801227455659851460485527038955065075302400000000000 + (152975615293413754678143561716342374954653043473093315203353297795471273242062692674309982291171806531501080906442722299523331559386780542364533261 : Int) * 289557014366305589433504111410255495749543832142717016812001910216537023417247149881456736667303464346499508734077267534603578271484375) * (39687659007658805981546917064332307059358539073405442904151351911622056168840645266099388520102914912960193083542257425687372156745998620032394854400000000000 : Int) = (-15291046923477513902794877300102987714217617672700901596969492613856143868468798562566894195122812320276737920688674427353930989684677573019047325003142915653 : Int) * 289557014366305589433504111410255495749543832142717016812001910216537023417247149881456736667303464346499508734077267534603578271484375 * 171808047652202623296739900711395268655231770880543042875114077539489420644331797688741941645467164125368801227455659851460485527038955065075302400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082P04LogY) * q11EdgeS002G029082P04LogP6) / ((1 : Rat) - (q11EdgeS002G029082P04LogY ^ 2))))) = N3.frac (-15291046923477513902794877300102987714217617672700901596969492613856143868468798562566894195122812320276737920688674427353930989684677573019047325003142915653) (39687659007658805981546917064332307059358539073405442904151351911622056168840645266099388520102914912960193083542257425687372156745998620032394854400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (39687659007658805981546917064332307059358539073405442904151351911622056168840645266099388520102914912960193083542257425687372156745998620032394854400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (747950430534 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (39687659007658805981546917064332307059358539073405442904151351911622056168840645266099388520102914912960193083542257425687372156745998620032394854400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-15291046923477513902794877300102987714217617672700901596969492613856143868468798562566894195122812320276737920688674427353930989684677573019047325003142915653 : Int) * 747950430534 + (1 : Int) * 39687659007658805981546917064332307059358539073405442904151351911622056168840645266099388520102914912960193083542257425687372156745998620032394854400000000000) * (39687659007658805981546917064332307059358539073405442904151351911622056168840645266099388520102914912960193083542257425687372156745998620032394854400000000000 : Int) = (-15291046923424452018761568087475407839009571260188963132288042664339760705389564224691682987822969463281539951115310484864632718759955869893688323403142915653 : Int) * 39687659007658805981546917064332307059358539073405442904151351911622056168840645266099388520102914912960193083542257425687372156745998620032394854400000000000 * 747950430534 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082P04LogY) * q11EdgeS002G029082P04LogP6) / ((1 : Rat) - (q11EdgeS002G029082P04LogY ^ 2))))) + ((q11EdgeS002G029082P04LogUp - q11EdgeS002G029082P04LogDown) / q11EdgeS002G029082P04LogDown)) = N3.frac (-15291046923424452018761568087475407839009571260188963132288042664339760705389564224691682987822969463281539951115310484864632718759955869893688323403142915653) (39687659007658805981546917064332307059358539073405442904151351911622056168840645266099388520102914912960193083542257425687372156745998620032394854400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G029082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (39687659007658805981546917064332307059358539073405442904151351911622056168840645266099388520102914912960193083542257425687372156745998620032394854400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (387574794996668027163544111956370186126548233138725028360853046011934142273834426426751841016630028446876885581467357672728243718222642773753856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-15291046923424452018761568087475407839009571260188963132288042664339760705389564224691682987822969463281539951115310484864632718759955869893688323403142915653 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 39687659007658805981546917064332307059358539073405442904151351911622056168840645266099388520102914912960193083542257425687372156745998620032394854400000000000) * (387574794996668027163544111956370186126548233138725028360853046011934142273834426426751841016630028446876885581467357672728243718222642773753856000000000000000000000 : Int) = (387966122704511567617483955160309198739359691903957363937069380478299186902244786229807617624668419939202287435476303857383556062182670477674961593744911798907403491 : Int) * 39687659007658805981546917064332307059358539073405442904151351911622056168840645266099388520102914912960193083542257425687372156745998620032394854400000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082P04LogY) * q11EdgeS002G029082P04LogP6) / ((1 : Rat) - (q11EdgeS002G029082P04LogY ^ 2))))) + ((q11EdgeS002G029082P04LogUp - q11EdgeS002G029082P04LogDown) / q11EdgeS002G029082P04LogDown)) + ((q11EdgeS002G029082P04LogK : Rat) * L2.hi)) = N3.frac (387966122704511567617483955160309198739359691903957363937069380478299186902244786229807617624668419939202287435476303857383556062182670477674961593744911798907403491) (387574794996668027163544111956370186126548233138725028360853046011934142273834426426751841016630028446876885581467357672728243718222642773753856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (387574794996668027163544111956370186126548233138725028360853046011934142273834426426751841016630028446876885581467357672728243718222642773753856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1100621784089 : Int) * 387574794996668027163544111956370186126548233138725028360853046011934142273834426426751841016630028446876885581467357672728243718222642773753856000000000000000000000 ≤ (387966122013810433343364431801469130378799950930419188513541268646146670980416023734383600679661232770757254582282269178753122864217969321293844831187232464707552029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185741850450737656743353227878992844519874727229559319671875904721122477065942506305672552365684069115489357558998253269810783959532694285040713899113003206001557504 rfl
  have hInt115 : (387966122013810433343364431801469130378799950930419188513541268646146670980416023734383600679661232770757254582282269178753122864217969321293844831187232464707552029 : Int) * 1099511627776 < ((1100621784089 : Int)+1) * 387574794996668027163544111956370186126548233138725028360853046011934142273834426426751841016630028446876885581467357672728243718222642773753856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201832944545930370420190884077377341606673505909165708688977141290811665207891920121079288650945959331387528022469104402917459758689948488713142100886996793998442495 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082P04LogY) * q11EdgeS002G029082P04LogP6) / ((1 : Rat) - (q11EdgeS002G029082P04LogY ^ 2))))) + ((q11EdgeS002G029082P04LogK : Rat) * L2.lo))) = N3.frac (1100621784089) 1099511627776 := root129_rdn_cert (1100621784089 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (387574794996668027163544111956370186126548233138725028360853046011934142273834426426751841016630028446876885581467357672728243718222642773753856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1100621786049 : Int)-1) * 387574794996668027163544111956370186126548233138725028360853046011934142273834426426751841016630028446876885581467357672728243718222642773753856000000000000000000000 < (387966122704511567617483955160309198739359691903957363937069380478299186902244786229807617624668419939202287435476303857383556062182670477674961593744911798907403491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360646904444773760819936427719954698919768210467661210226537242445837584703661758828275040383556716880841213738385220221379158603366721529750103734227590687034966015 rfl
  have hInt119 : (387966122704511567617483955160309198739359691903957363937069380478299186902244786229807617624668419939202287435476303857383556062182670477674961593744911798907403491 : Int) * 1099511627776 ≤ (1100621786049 : Int) * 387574794996668027163544111956370186126548233138725028360853046011934142273834426426751841016630028446876885581467357672728243718222642773753856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26927890551894266343607684236415487206780022671063818134315803566096557570172667598476800633073311566035671843082137451349085114855921244003752265772409312965033984 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082P04LogY) * q11EdgeS002G029082P04LogP6) / ((1 : Rat) - (q11EdgeS002G029082P04LogY ^ 2))))) + ((q11EdgeS002G029082P04LogUp - q11EdgeS002G029082P04LogDown) / q11EdgeS002G029082P04LogDown)) + ((q11EdgeS002G029082P04LogK : Rat) * L2.hi))) = N3.frac (1100621786049) 1099511627776 := root129_rup_cert (1100621786049 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G029082P04LogPositive.lo = N3.frac (1100621784089) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G029082P04LogPositive.hi = N3.frac (1100621786049) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1100621784089 : Int) * 1099511627776 = (1100621784089 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082P04LogY) * q11EdgeS002G029082P04LogP6) / ((1 : Rat) - (q11EdgeS002G029082P04LogY ^ 2))))) + ((q11EdgeS002G029082P04LogK : Rat) * L2.lo))) = q11EdgeS002G029082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1100621786049 : Int) * 1099511627776 = (1100621786049 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G029082P04LogY * q11EdgeS002G029082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082P04LogY) * q11EdgeS002G029082P04LogP6) / ((1 : Rat) - (q11EdgeS002G029082P04LogY ^ 2))))) + ((q11EdgeS002G029082P04LogUp - q11EdgeS002G029082P04LogDown) / q11EdgeS002G029082P04LogDown)) + ((q11EdgeS002G029082P04LogK : Rat) * L2.hi))) = q11EdgeS002G029082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G029082P04LogValue : QI := ⟨((1100621784089 : Rat) / 1099511627776), ((1100621786049 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G029082P04LogValue_exact : logI q11EdgeS002G029082P04LogArgument = q11EdgeS002G029082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G029082P04LogArgument q11EdgeS002G029082P04LogK q11EdgeS002G029082P04LogPositive q11EdgeS002G029082P04LogValue q11EdgeS002G029082P04LogK_exact q11EdgeS002G029082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P04LogArgument = N3.frac (1052754037666001156815175331477948122921) (386895728095051713413007314598025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (386895728095051713413007314598025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386895728095051713413007314598024999999 rfl
  have hInt7 : (0 : Int) * 386895728095051713413007314598025000000 < (1052754037666001156815175331477948122921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1052754037666001156815175331477948122920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G029082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082P04LogPositive.lo = N3.frac (1100621784089) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G029082P04LogPositive.hi = N3.frac (1100621786049) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G029082P04LogValue.lo = N3.frac (1100621784089) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G029082P04LogValue.hi = N3.frac (1100621786049) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1100621784089 : Int) * 1099511627776 = (1100621784089 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G029082P04LogPositive.lo = q11EdgeS002G029082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1100621786049 : Int) * 1099511627776 = (1100621786049 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G029082P04LogPositive.hi = q11EdgeS002G029082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G029082P04AtanMagnitude : Rat := ((32226961159500607411 : Rat) / 3765237321875000000)
def q11EdgeS002G029082P04AtanReduced : Rat := ((3765237321875000000 : Rat) / 32226961159500607411)
def q11EdgeS002G029082P04AtanRatio : Rat := ((3765237321875000000 : Rat) / 32226961159500607411)
def q11EdgeS002G029082P04AtanDown : Rat := ((128461451771 : Rat) / 1099511627776)
def q11EdgeS002G029082P04AtanUp : Rat := ((32115362943 : Rat) / 274877906944)
def q11EdgeS002G029082P04AtanIndex : Nat := 0
theorem q11EdgeS002G029082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G029082P04AtanArgument = q11EdgeS002G029082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G029082P04AtanArgument = N3.frac (32226961159500607411) (3765237321875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt5 : (0 : Int) * 3765237321875000000 ≤ (32226961159500607411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32226961159500607411 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G029082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G029082P04AtanMagnitude = N3.frac (32226961159500607411) (3765237321875000000) := rfl
  have hInt8 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (32226961159500607411 : Int) * 3765237321875000000 = (32226961159500607411 : Int) * 3765237321875000000 := rfl
  have hBridge11 : q11EdgeS002G029082P04AtanArgument = q11EdgeS002G029082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G029082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G029082P04AtanMagnitude = q11EdgeS002G029082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G029082P04AtanMagnitude = N3.frac (32226961159500607411) (3765237321875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt5 : (1 : Int) * 3765237321875000000 < (32226961159500607411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28461723837625607410 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G029082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32226961159500607411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (32226961159500607411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3765237321875000000 * (32226961159500607411 : Int) = (3765237321875000000 : Int) * 1 * (32226961159500607411 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G029082P04AtanMagnitude) = N3.frac (3765237321875000000) (32226961159500607411) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G029082P04AtanReduced = N3.frac (3765237321875000000) (32226961159500607411) := rfl
  have hInt14 : (32226961159500607411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (32226961159500607411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3765237321875000000 : Int) * 32226961159500607411 = (3765237321875000000 : Int) * 32226961159500607411 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G029082P04AtanMagnitude) = q11EdgeS002G029082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G029082P04AtanIndex_exact : atIdx q11EdgeS002G029082P04AtanReduced = q11EdgeS002G029082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G029082P04AtanReduced = N3.frac (3765237321875000000) (32226961159500607411) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (32226961159500607411 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32226961159500607410 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3765237321875000000 : Int) * 8 < (1 : Int) * 32226961159500607411 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2105062584500607410 rfl
  have hBridge13 : q11EdgeS002G029082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G029082P04AtanIndex]
theorem q11EdgeS002G029082P04AtanRatio_exact : (q11EdgeS002G029082P04AtanReduced - (q11EdgeS002G029082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G029082P04AtanReduced * ((q11EdgeS002G029082P04AtanIndex : Rat) / 4)) = q11EdgeS002G029082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G029082P04AtanReduced = N3.frac (3765237321875000000) (32226961159500607411) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G029082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G029082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G029082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G029082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (32226961159500607411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32226961159500607411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3765237321875000000 : Int) * 1 - (0 : Int) * 32226961159500607411) * (32226961159500607411 : Int) = (3765237321875000000 : Int) * 32226961159500607411 * 1 := rfl
  have hBridge16 : (q11EdgeS002G029082P04AtanReduced - ((q11EdgeS002G029082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (3765237321875000000) (32226961159500607411) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (32226961159500607411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3765237321875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 32226961159500607411 * 1 := rfl
  have hBridge22 : (q11EdgeS002G029082P04AtanReduced * ((q11EdgeS002G029082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G029082P04AtanReduced * ((q11EdgeS002G029082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32226961159500607411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32226961159500607411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3765237321875000000 : Int) * 1 * (32226961159500607411 : Int) = (3765237321875000000 : Int) * 32226961159500607411 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G029082P04AtanReduced - ((q11EdgeS002G029082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082P04AtanReduced * ((q11EdgeS002G029082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3765237321875000000) (32226961159500607411) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G029082P04AtanRatio = N3.frac (3765237321875000000) (32226961159500607411) := rfl
  have hInt35 : (32226961159500607411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (32226961159500607411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3765237321875000000 : Int) * 32226961159500607411 = (3765237321875000000 : Int) * 32226961159500607411 := rfl
  have hBridge38 : ((q11EdgeS002G029082P04AtanReduced - ((q11EdgeS002G029082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082P04AtanReduced * ((q11EdgeS002G029082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G029082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G029082P04AtanDown_exact : rdn q11EdgeS002G029082P04AtanRatio = q11EdgeS002G029082P04AtanDown := by
  have hBridge1 : q11EdgeS002G029082P04AtanRatio = N3.frac (3765237321875000000) (32226961159500607411) := rfl
  have hInt2 : 0 < (32226961159500607411 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (128461451771 : Int) * 32226961159500607411 ≤ (3765237321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20650585026618325119 rfl
  have hInt4 : (3765237321875000000 : Int) * 1099511627776 < ((128461451771 : Int)+1) * 32226961159500607411 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11576376132882282291 rfl
  have hBridge5 : (rdn q11EdgeS002G029082P04AtanRatio) = N3.frac (128461451771) 1099511627776 := root129_rdn_cert (128461451771 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082P04AtanDown = N3.frac (128461451771) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (128461451771 : Int) * 1099511627776 = (128461451771 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G029082P04AtanRatio) = q11EdgeS002G029082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G029082P04AtanUp_exact : rup q11EdgeS002G029082P04AtanRatio = q11EdgeS002G029082P04AtanUp := by
  have hBridge1 : q11EdgeS002G029082P04AtanRatio = N3.frac (3765237321875000000) (32226961159500607411) := rfl
  have hInt2 : 0 < (32226961159500607411 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((128461451772 : Int)-1) * 32226961159500607411 < (3765237321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20650585026618325118 rfl
  have hInt4 : (3765237321875000000 : Int) * 1099511627776 ≤ (128461451772 : Int) * 32226961159500607411 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11576376132882282292 rfl
  have hBridge5 : (rup q11EdgeS002G029082P04AtanRatio) = N3.frac (128461451772) 1099511627776 := root129_rup_cert (128461451772 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082P04AtanUp = N3.frac (32115362943) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (128461451772 : Int) * 274877906944 = (32115362943 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G029082P04AtanRatio) = q11EdgeS002G029082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G029082P04AtanH0 : Rat := ((8907113697777200671565693645626839153868126441695742585411251318922773708676500162512751373680256049016466563577956846011293 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G029082P04AtanH1 : Rat := ((2447054088040596456368241014280412263938584153832868215214728537238088416570792781358250772293295067 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G029082P04AtanH2 : Rat := ((1212611840552112812981275246758015873690610143366909892310853926684693453293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G029082P04AtanH3 : Rat := ((143169660215061811220452989287273145856575390892495 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G029082P04AtanH4 : Rat := ((13149662914440904290439967 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G029082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082P04AtanP1 : Rat := ((16502344591112959036441 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G029082P04AtanP2 : Rat := ((272327377003835135169046176225175679165946481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G029082P04AtanP3 : Rat := ((4494040216911218367215521195289077114824339629490367344033534714121 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G029082P04AtanP4 : Rat := ((74162200265788953602068301788328562985602793739210009347936200555258576101209432556283361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G029082P04AtanP5 : Rat := ((1223850184421178391505009800724730779830943865751512832112313226342648035856819885835356313457948494958720958201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G029082P04AtanP6 : Rat := ((20196397471215430632479135294809925031388515409777945871026573825086810431877811154111117368092926325276755395609752706299177196802641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G029082P04AtanH6_exact : hsum (-q11EdgeS002G029082P04AtanDown ^ 2) 6 0 = q11EdgeS002G029082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G029082P04AtanDown = N3.frac (128461451771) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128461451771 : Int) * (128461451771 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16502344591112959036441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanDown) = N3.frac (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P04AtanDown ^ 2) = (q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanDown) := pow_two q11EdgeS002G029082P04AtanDown
  have hBridge8 : (q11EdgeS002G029082P04AtanDown ^ 2) = N3.frac (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P04AtanDown ^ 2)) = N3.frac (-16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G029082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G029082P04AtanH5_exact : hsum (-q11EdgeS002G029082P04AtanDown ^ 2) 5 1 = q11EdgeS002G029082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G029082P04AtanDown = N3.frac (128461451771) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128461451771 : Int) * (128461451771 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16502344591112959036441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanDown) = N3.frac (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P04AtanDown ^ 2) = (q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanDown) := pow_two q11EdgeS002G029082P04AtanDown
  have hBridge8 : (q11EdgeS002G029082P04AtanDown ^ 2) = N3.frac (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P04AtanDown ^ 2)) = N3.frac (-16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16502344591112959036441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P04AtanDown ^ 2)) * q11EdgeS002G029082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082P04AtanDown ^ 2)) * q11EdgeS002G029082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082P04AtanDown ^ 2)) * q11EdgeS002G029082P04AtanH6)) = q11EdgeS002G029082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P04AtanDown ^ 2) 5 0 q11EdgeS002G029082P04AtanH6 q11EdgeS002G029082P04AtanH5 q11EdgeS002G029082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_95398187586ec494 : q11EdgeS002G029082P04AtanH4 = N3.frac (13149662914440904290439967) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G029082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P04AtanH4_exact : hsum (-q11EdgeS002G029082P04AtanDown ^ 2) 4 2 = q11EdgeS002G029082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G029082P04AtanDown = N3.frac (128461451771) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128461451771 : Int) * (128461451771 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16502344591112959036441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanDown) = N3.frac (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P04AtanDown ^ 2) = (q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanDown) := pow_two q11EdgeS002G029082P04AtanDown
  have hBridge8 : (q11EdgeS002G029082P04AtanDown ^ 2) = N3.frac (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P04AtanDown ^ 2)) = N3.frac (-16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P04AtanH4 = N3.frac (13149662914440904290439967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_95398187586ec494
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16502344591112959036441 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16502344591112959036441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P04AtanDown ^ 2)) * q11EdgeS002G029082P04AtanH5) = N3.frac (-16502344591112959036441) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16502344591112959036441 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13149662914440904290439967 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082P04AtanDown ^ 2)) * q11EdgeS002G029082P04AtanH5)) = N3.frac (13149662914440904290439967) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13149662914440904290439967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13149662914440904290439967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082P04AtanDown ^ 2)) * q11EdgeS002G029082P04AtanH5)) = q11EdgeS002G029082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P04AtanDown ^ 2) 4 1 q11EdgeS002G029082P04AtanH5 q11EdgeS002G029082P04AtanH4 q11EdgeS002G029082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ec8ec5d47a31ac32 : q11EdgeS002G029082P04AtanH3 = N3.frac (143169660215061811220452989287273145856575390892495) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G029082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P04AtanH3_exact : hsum (-q11EdgeS002G029082P04AtanDown ^ 2) 3 3 = q11EdgeS002G029082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G029082P04AtanDown = N3.frac (128461451771) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128461451771 : Int) * (128461451771 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16502344591112959036441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanDown) = N3.frac (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P04AtanDown ^ 2) = (q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanDown) := pow_two q11EdgeS002G029082P04AtanDown
  have hBridge8 : (q11EdgeS002G029082P04AtanDown ^ 2) = N3.frac (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P04AtanDown ^ 2)) = N3.frac (-16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P04AtanH3 = N3.frac (143169660215061811220452989287273145856575390892495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ec8ec5d47a31ac32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P04AtanH4 = N3.frac (13149662914440904290439967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_95398187586ec494
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16502344591112959036441 : Int) * (13149662914440904290439967 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-217000268671082525958829878805553298480275837447 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P04AtanDown ^ 2)) * q11EdgeS002G029082P04AtanH4) = N3.frac (-217000268671082525958829878805553298480275837447) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-217000268671082525958829878805553298480275837447 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143169660215061811220452989287273145856575390892495 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082P04AtanDown ^ 2)) * q11EdgeS002G029082P04AtanH4)) = N3.frac (143169660215061811220452989287273145856575390892495) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143169660215061811220452989287273145856575390892495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143169660215061811220452989287273145856575390892495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082P04AtanDown ^ 2)) * q11EdgeS002G029082P04AtanH4)) = q11EdgeS002G029082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P04AtanDown ^ 2) 3 2 q11EdgeS002G029082P04AtanH4 q11EdgeS002G029082P04AtanH3 q11EdgeS002G029082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e22dbf09ea57986f : q11EdgeS002G029082P04AtanH2 = N3.frac (1212611840552112812981275246758015873690610143366909892310853926684693453293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G029082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P04AtanH2_exact : hsum (-q11EdgeS002G029082P04AtanDown ^ 2) 2 4 = q11EdgeS002G029082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G029082P04AtanDown = N3.frac (128461451771) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128461451771 : Int) * (128461451771 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16502344591112959036441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanDown) = N3.frac (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P04AtanDown ^ 2) = (q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanDown) := pow_two q11EdgeS002G029082P04AtanDown
  have hBridge8 : (q11EdgeS002G029082P04AtanDown ^ 2) = N3.frac (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P04AtanDown ^ 2)) = N3.frac (-16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P04AtanH2 = N3.frac (1212611840552112812981275246758015873690610143366909892310853926684693453293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e22dbf09ea57986f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P04AtanH3 = N3.frac (143169660215061811220452989287273145856575390892495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ec8ec5d47a31ac32
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16502344591112959036441 : Int) * (143169660215061811220452989287273145856575390892495 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2362635067861505483989984251365331555567239433578809133483834162218410295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P04AtanDown ^ 2)) * q11EdgeS002G029082P04AtanH3) = N3.frac (-2362635067861505483989984251365331555567239433578809133483834162218410295) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2362635067861505483989984251365331555567239433578809133483834162218410295 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212611840552112812981275246758015873690610143366909892310853926684693453293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082P04AtanDown ^ 2)) * q11EdgeS002G029082P04AtanH3)) = N3.frac (1212611840552112812981275246758015873690610143366909892310853926684693453293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212611840552112812981275246758015873690610143366909892310853926684693453293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212611840552112812981275246758015873690610143366909892310853926684693453293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082P04AtanDown ^ 2)) * q11EdgeS002G029082P04AtanH3)) = q11EdgeS002G029082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P04AtanDown ^ 2) 2 3 q11EdgeS002G029082P04AtanH3 q11EdgeS002G029082P04AtanH2 q11EdgeS002G029082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_502cbd8ae128499d : q11EdgeS002G029082P04AtanH1 = N3.frac (2447054088040596456368241014280412263938584153832868215214728537238088416570792781358250772293295067) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G029082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P04AtanH1_exact : hsum (-q11EdgeS002G029082P04AtanDown ^ 2) 1 5 = q11EdgeS002G029082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G029082P04AtanDown = N3.frac (128461451771) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128461451771 : Int) * (128461451771 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16502344591112959036441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanDown) = N3.frac (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P04AtanDown ^ 2) = (q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanDown) := pow_two q11EdgeS002G029082P04AtanDown
  have hBridge8 : (q11EdgeS002G029082P04AtanDown ^ 2) = N3.frac (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P04AtanDown ^ 2)) = N3.frac (-16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P04AtanH1 = N3.frac (2447054088040596456368241014280412263938584153832868215214728537238088416570792781358250772293295067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_502cbd8ae128499d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P04AtanH2 = N3.frac (1212611840552112812981275246758015873690610143366909892310853926684693453293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e22dbf09ea57986f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16502344591112959036441 : Int) * (1212611840552112812981275246758015873690610143366909892310853926684693453293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-20010938448054688798009056345420428427539569489065734074104519796575366705847053918270438118450213 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P04AtanDown ^ 2)) * q11EdgeS002G029082P04AtanH2) = N3.frac (-20010938448054688798009056345420428427539569489065734074104519796575366705847053918270438118450213) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-20010938448054688798009056345420428427539569489065734074104519796575366705847053918270438118450213 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2447054088040596456368241014280412263938584153832868215214728537238088416570792781358250772293295067 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082P04AtanDown ^ 2)) * q11EdgeS002G029082P04AtanH2)) = N3.frac (2447054088040596456368241014280412263938584153832868215214728537238088416570792781358250772293295067) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2447054088040596456368241014280412263938584153832868215214728537238088416570792781358250772293295067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2447054088040596456368241014280412263938584153832868215214728537238088416570792781358250772293295067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082P04AtanDown ^ 2)) * q11EdgeS002G029082P04AtanH2)) = q11EdgeS002G029082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P04AtanDown ^ 2) 1 4 q11EdgeS002G029082P04AtanH2 q11EdgeS002G029082P04AtanH1 q11EdgeS002G029082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d3e2e89ebba68130 : q11EdgeS002G029082P04AtanH0 = N3.frac (8907113697777200671565693645626839153868126441695742585411251318922773708676500162512751373680256049016466563577956846011293) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G029082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P04AtanH0_exact : hsum (-q11EdgeS002G029082P04AtanDown ^ 2) 0 6 = q11EdgeS002G029082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G029082P04AtanDown = N3.frac (128461451771) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128461451771 : Int) * (128461451771 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16502344591112959036441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanDown) = N3.frac (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P04AtanDown ^ 2) = (q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanDown) := pow_two q11EdgeS002G029082P04AtanDown
  have hBridge8 : (q11EdgeS002G029082P04AtanDown ^ 2) = N3.frac (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P04AtanDown ^ 2)) = N3.frac (-16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P04AtanH0 = N3.frac (8907113697777200671565693645626839153868126441695742585411251318922773708676500162512751373680256049016466563577956846011293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d3e2e89ebba68130
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P04AtanH1 = N3.frac (2447054088040596456368241014280412263938584153832868215214728537238088416570792781358250772293295067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_502cbd8ae128499d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16502344591112959036441 : Int) * (2447054088040596456368241014280412263938584153832868215214728537238088416570792781358250772293295067 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-40382129793937591592066285363596990684304130457516886546983351490570301611854576878969775435421536908937927307613218536547 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P04AtanDown ^ 2)) * q11EdgeS002G029082P04AtanH1) = N3.frac (-40382129793937591592066285363596990684304130457516886546983351490570301611854576878969775435421536908937927307613218536547) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-40382129793937591592066285363596990684304130457516886546983351490570301611854576878969775435421536908937927307613218536547 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8907113697777200671565693645626839153868126441695742585411251318922773708676500162512751373680256049016466563577956846011293 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082P04AtanDown ^ 2)) * q11EdgeS002G029082P04AtanH1)) = N3.frac (8907113697777200671565693645626839153868126441695742585411251318922773708676500162512751373680256049016466563577956846011293) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8907113697777200671565693645626839153868126441695742585411251318922773708676500162512751373680256049016466563577956846011293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8907113697777200671565693645626839153868126441695742585411251318922773708676500162512751373680256049016466563577956846011293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082P04AtanDown ^ 2)) * q11EdgeS002G029082P04AtanH1)) = q11EdgeS002G029082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P04AtanDown ^ 2) 0 5 q11EdgeS002G029082P04AtanH1 q11EdgeS002G029082P04AtanH0 q11EdgeS002G029082P04AtanH1_exact hBridge33
theorem q11EdgeS002G029082P04AtanP0_exact : (q11EdgeS002G029082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G029082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G029082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6f62532efd79054a : q11EdgeS002G029082P04AtanP1 = N3.frac (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G029082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P04AtanP1_exact : (q11EdgeS002G029082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G029082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G029082P04AtanP1 = N3.frac (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6f62532efd79054a
  have hBridge2 : q11EdgeS002G029082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082P04AtanDown = N3.frac (128461451771) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128461451771 : Int) * (128461451771 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16502344591112959036441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanDown) = N3.frac (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P04AtanDown ^ 2) = (q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanDown) := pow_two q11EdgeS002G029082P04AtanDown
  have hBridge10 : (q11EdgeS002G029082P04AtanDown ^ 2) = N3.frac (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16502344591112959036441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16502344591112959036441 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P04AtanP0 * (q11EdgeS002G029082P04AtanDown ^ 2)) = N3.frac (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16502344591112959036441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16502344591112959036441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P04AtanP0 * (q11EdgeS002G029082P04AtanDown ^ 2)) = q11EdgeS002G029082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P04AtanDown ^ 2) 0 q11EdgeS002G029082P04AtanP0 q11EdgeS002G029082P04AtanP1 q11EdgeS002G029082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_88497c1c1494345c : q11EdgeS002G029082P04AtanP2 = N3.frac (272327377003835135169046176225175679165946481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G029082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P04AtanP2_exact : (q11EdgeS002G029082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G029082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G029082P04AtanP2 = N3.frac (272327377003835135169046176225175679165946481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_88497c1c1494345c
  have hBridge2 : q11EdgeS002G029082P04AtanP1 = N3.frac (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6f62532efd79054a
  have hBridge3 : q11EdgeS002G029082P04AtanDown = N3.frac (128461451771) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128461451771 : Int) * (128461451771 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16502344591112959036441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanDown) = N3.frac (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P04AtanDown ^ 2) = (q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanDown) := pow_two q11EdgeS002G029082P04AtanDown
  have hBridge10 : (q11EdgeS002G029082P04AtanDown ^ 2) = N3.frac (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16502344591112959036441 : Int) * (16502344591112959036441 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (272327377003835135169046176225175679165946481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P04AtanP1 * (q11EdgeS002G029082P04AtanDown ^ 2)) = N3.frac (272327377003835135169046176225175679165946481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (272327377003835135169046176225175679165946481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (272327377003835135169046176225175679165946481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P04AtanP1 * (q11EdgeS002G029082P04AtanDown ^ 2)) = q11EdgeS002G029082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P04AtanDown ^ 2) 1 q11EdgeS002G029082P04AtanP1 q11EdgeS002G029082P04AtanP2 q11EdgeS002G029082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4785e53e452fe2f4 : q11EdgeS002G029082P04AtanP3 = N3.frac (4494040216911218367215521195289077114824339629490367344033534714121) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G029082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P04AtanP3_exact : (q11EdgeS002G029082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G029082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G029082P04AtanP3 = N3.frac (4494040216911218367215521195289077114824339629490367344033534714121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4785e53e452fe2f4
  have hBridge2 : q11EdgeS002G029082P04AtanP2 = N3.frac (272327377003835135169046176225175679165946481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_88497c1c1494345c
  have hBridge3 : q11EdgeS002G029082P04AtanDown = N3.frac (128461451771) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128461451771 : Int) * (128461451771 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16502344591112959036441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanDown) = N3.frac (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P04AtanDown ^ 2) = (q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanDown) := pow_two q11EdgeS002G029082P04AtanDown
  have hBridge10 : (q11EdgeS002G029082P04AtanDown ^ 2) = N3.frac (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (272327377003835135169046176225175679165946481 : Int) * (16502344591112959036441 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4494040216911218367215521195289077114824339629490367344033534714121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P04AtanP2 * (q11EdgeS002G029082P04AtanDown ^ 2)) = N3.frac (4494040216911218367215521195289077114824339629490367344033534714121) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4494040216911218367215521195289077114824339629490367344033534714121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4494040216911218367215521195289077114824339629490367344033534714121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P04AtanP2 * (q11EdgeS002G029082P04AtanDown ^ 2)) = q11EdgeS002G029082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P04AtanDown ^ 2) 2 q11EdgeS002G029082P04AtanP2 q11EdgeS002G029082P04AtanP3 q11EdgeS002G029082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a4a3c35eca442c83 : q11EdgeS002G029082P04AtanP4 = N3.frac (74162200265788953602068301788328562985602793739210009347936200555258576101209432556283361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G029082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P04AtanP4_exact : (q11EdgeS002G029082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G029082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G029082P04AtanP4 = N3.frac (74162200265788953602068301788328562985602793739210009347936200555258576101209432556283361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a4a3c35eca442c83
  have hBridge2 : q11EdgeS002G029082P04AtanP3 = N3.frac (4494040216911218367215521195289077114824339629490367344033534714121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4785e53e452fe2f4
  have hBridge3 : q11EdgeS002G029082P04AtanDown = N3.frac (128461451771) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128461451771 : Int) * (128461451771 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16502344591112959036441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanDown) = N3.frac (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P04AtanDown ^ 2) = (q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanDown) := pow_two q11EdgeS002G029082P04AtanDown
  have hBridge10 : (q11EdgeS002G029082P04AtanDown ^ 2) = N3.frac (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4494040216911218367215521195289077114824339629490367344033534714121 : Int) * (16502344591112959036441 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (74162200265788953602068301788328562985602793739210009347936200555258576101209432556283361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P04AtanP3 * (q11EdgeS002G029082P04AtanDown ^ 2)) = N3.frac (74162200265788953602068301788328562985602793739210009347936200555258576101209432556283361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74162200265788953602068301788328562985602793739210009347936200555258576101209432556283361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (74162200265788953602068301788328562985602793739210009347936200555258576101209432556283361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P04AtanP3 * (q11EdgeS002G029082P04AtanDown ^ 2)) = q11EdgeS002G029082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P04AtanDown ^ 2) 3 q11EdgeS002G029082P04AtanP3 q11EdgeS002G029082P04AtanP4 q11EdgeS002G029082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_df734f160a468706 : q11EdgeS002G029082P04AtanP5 = N3.frac (1223850184421178391505009800724730779830943865751512832112313226342648035856819885835356313457948494958720958201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G029082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P04AtanP5_exact : (q11EdgeS002G029082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G029082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G029082P04AtanP5 = N3.frac (1223850184421178391505009800724730779830943865751512832112313226342648035856819885835356313457948494958720958201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_df734f160a468706
  have hBridge2 : q11EdgeS002G029082P04AtanP4 = N3.frac (74162200265788953602068301788328562985602793739210009347936200555258576101209432556283361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a4a3c35eca442c83
  have hBridge3 : q11EdgeS002G029082P04AtanDown = N3.frac (128461451771) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128461451771 : Int) * (128461451771 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16502344591112959036441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanDown) = N3.frac (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P04AtanDown ^ 2) = (q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanDown) := pow_two q11EdgeS002G029082P04AtanDown
  have hBridge10 : (q11EdgeS002G029082P04AtanDown ^ 2) = N3.frac (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74162200265788953602068301788328562985602793739210009347936200555258576101209432556283361 : Int) * (16502344591112959036441 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1223850184421178391505009800724730779830943865751512832112313226342648035856819885835356313457948494958720958201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P04AtanP4 * (q11EdgeS002G029082P04AtanDown ^ 2)) = N3.frac (1223850184421178391505009800724730779830943865751512832112313226342648035856819885835356313457948494958720958201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1223850184421178391505009800724730779830943865751512832112313226342648035856819885835356313457948494958720958201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1223850184421178391505009800724730779830943865751512832112313226342648035856819885835356313457948494958720958201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P04AtanP4 * (q11EdgeS002G029082P04AtanDown ^ 2)) = q11EdgeS002G029082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P04AtanDown ^ 2) 4 q11EdgeS002G029082P04AtanP4 q11EdgeS002G029082P04AtanP5 q11EdgeS002G029082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5ca7579797b2b03e : q11EdgeS002G029082P04AtanP6 = N3.frac (20196397471215430632479135294809925031388515409777945871026573825086810431877811154111117368092926325276755395609752706299177196802641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G029082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P04AtanP6_exact : (q11EdgeS002G029082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G029082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G029082P04AtanP6 = N3.frac (20196397471215430632479135294809925031388515409777945871026573825086810431877811154111117368092926325276755395609752706299177196802641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5ca7579797b2b03e
  have hBridge2 : q11EdgeS002G029082P04AtanP5 = N3.frac (1223850184421178391505009800724730779830943865751512832112313226342648035856819885835356313457948494958720958201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_df734f160a468706
  have hBridge3 : q11EdgeS002G029082P04AtanDown = N3.frac (128461451771) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128461451771 : Int) * (128461451771 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16502344591112959036441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanDown) = N3.frac (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P04AtanDown ^ 2) = (q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanDown) := pow_two q11EdgeS002G029082P04AtanDown
  have hBridge10 : (q11EdgeS002G029082P04AtanDown ^ 2) = N3.frac (16502344591112959036441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1223850184421178391505009800724730779830943865751512832112313226342648035856819885835356313457948494958720958201 : Int) * (16502344591112959036441 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (20196397471215430632479135294809925031388515409777945871026573825086810431877811154111117368092926325276755395609752706299177196802641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P04AtanP5 * (q11EdgeS002G029082P04AtanDown ^ 2)) = N3.frac (20196397471215430632479135294809925031388515409777945871026573825086810431877811154111117368092926325276755395609752706299177196802641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20196397471215430632479135294809925031388515409777945871026573825086810431877811154111117368092926325276755395609752706299177196802641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (20196397471215430632479135294809925031388515409777945871026573825086810431877811154111117368092926325276755395609752706299177196802641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P04AtanP5 * (q11EdgeS002G029082P04AtanDown ^ 2)) = q11EdgeS002G029082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P04AtanDown ^ 2) 5 q11EdgeS002G029082P04AtanP5 q11EdgeS002G029082P04AtanP6 q11EdgeS002G029082P04AtanP5_exact hBridge19
def q11EdgeS002G029082P04AtanSeries : QI := ⟨((17982614209559510118117875689806577930090382634556761165171293928068791808054052827427490840055502953663290702763706951711952752278377573809259325723956357525949 : Rat) / (45045 * 2 ^ 520)), ((17982614209718108879246956217571572313547743213522857429641629559233881711882234666199734617865296657760228094676610273292676283474556223035725701450210804076099 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G029082P04AtanShifted : QI := ⟨((17982614209559510118117875689806577930090382634556761165171293928068791808054052827427490840055502953663290702763706951711952752278377573809259325723956357525949 : Rat) / (45045 * 2 ^ 520)), ((17982614209718108879246956217571572313547743213522857429641629559233881711882234666199734617865296657760228094676610273292676283474556223035725701450210804076099 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G029082P04AtanPositive : QI := ⟨((4289283449419094684776046739611707843974773906888808837776103264818130118156081057255887628255620463122648397451374774741179062172403034090047202045674717571752346647845218057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4289283449422119716092844807739653794864089700549976929705540709770188488445761840624375477673310020126939724726591666462010061776871413823174257702105391878650339597539530999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G029082P04AtanValue : QI := ⟨((1599227150817 : Rat) / 1099511627776), ((1599227150819 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b346f82a8cbc5254 : q11EdgeS002G029082P04AtanSeries.lo = N3.frac (17982614209559510118117875689806577930090382634556761165171293928068791808054052827427490840055502953663290702763706951711952752278377573809259325723956357525949) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3ad4b8221395a958 : q11EdgeS002G029082P04AtanSeries.hi = N3.frac (17982614209718108879246956217571572313547743213522857429641629559233881711882234666199734617865296657760228094676610273292676283474556223035725701450210804076099) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P04AtanSeries_exact : atser q11EdgeS002G029082P04AtanRatio = q11EdgeS002G029082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G029082P04AtanRatio q11EdgeS002G029082P04AtanDown q11EdgeS002G029082P04AtanUp q11EdgeS002G029082P04AtanH0 q11EdgeS002G029082P04AtanP6 q11EdgeS002G029082P04AtanSeries
    q11EdgeS002G029082P04AtanDown_exact q11EdgeS002G029082P04AtanUp_exact q11EdgeS002G029082P04AtanH0_exact q11EdgeS002G029082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P04AtanDown = N3.frac (128461451771) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G029082P04AtanUp = N3.frac (32115362943) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G029082P04AtanH0 = N3.frac (8907113697777200671565693645626839153868126441695742585411251318922773708676500162512751373680256049016466563577956846011293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d3e2e89ebba68130
  have hBridge7 : q11EdgeS002G029082P04AtanP6 = N3.frac (20196397471215430632479135294809925031388515409777945871026573825086810431877811154111117368092926325276755395609752706299177196802641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5ca7579797b2b03e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (128461451771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128461451771 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G029082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (128461451771 : Int) * (8907113697777200671565693645626839153868126441695742585411251318922773708676500162512751373680256049016466563577956846011293 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1144220756705819333973725165315853363027804772984027479591838309506558034450693029867705472762540211215659831441903808572598989440849903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanH0) = N3.frac (1144220756705819333973725165315853363027804772984027479591838309506558034450693029867705472762540211215659831441903808572598989440849903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (128461451771 : Int) * (20196397471215430632479135294809925031388515409777945871026573825086810431877811154111117368092926325276755395609752706299177196802641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2594458539696487402945214464838009051031841433476479895330328799690760288182891118538891152156189909380796171480486272417488479364045442226927211 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanP6) = N3.frac (2594458539696487402945214464838009051031841433476479895330328799690760288182891118538891152156189909380796171480486272417488479364045442226927211) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2594458539696487402945214464838009051031841433476479895330328799690760288182891118538891152156189909380796171480486272417488479364045442226927211 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2594458539696487402945214464838009051031841433476479895330328799690760288182891118538891152156189909380796171480486272417488479364045442226927211 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanP6) / (13 : Rat)) = N3.frac (2594458539696487402945214464838009051031841433476479895330328799690760288182891118538891152156189909380796171480486272417488479364045442226927211) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1144220756705819333973725165315853363027804772984027479591838309506558034450693029867705472762540211215659831441903808572598989440849903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2594458539696487402945214464838009051031841433476479895330328799690760288182891118538891152156189909380796171480486272417488479364045442226927211 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17982614209559510118117875689806577930090382634556761165171293928068791808054052827427490840055502953663290702763706951711952752278377573809259325723956357525949 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanH0) - ((q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanP6) / (13 : Rat))) = N3.frac (17982614209559510118117875689806577930090382634556761165171293928068791808054052827427490840055502953663290702763706951711952752278377573809259325723956357525949) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1144220756705819333973725165315853363027804772984027479591838309506558034450693029867705472762540211215659831441903808572598989440849903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2594458539696487402945214464838009051031841433476479895330328799690760288182891118538891152156189909380796171480486272417488479364045442226927211 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17982614209577489715797972347508988266331710037280411826305285933743430986635909796224598275506977469347733098835715869180312522146230768971252160638588963098179 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanH0) + ((q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanP6) / (13 : Rat))) = N3.frac (17982614209577489715797972347508988266331710037280411826305285933743430986635909796224598275506977469347733098835715869180312522146230768971252160638588963098179) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((32115362943 : Int) * 1099511627776 - (128461451771 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G029082P04AtanUp - q11EdgeS002G029082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((17982614209577489715797972347508988266331710037280411826305285933743430986635909796224598275506977469347733098835715869180312522146230768971252160638588963098179 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17982614209718108879246956217571572313547743213522857429641629559233881711882234666199734617865296657760228094676610273292676283474556223035725701450210804076099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanH0) + ((q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G029082P04AtanUp - q11EdgeS002G029082P04AtanDown)) = N3.frac (17982614209718108879246956217571572313547743213522857429641629559233881711882234666199734617865296657760228094676610273292676283474556223035725701450210804076099) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G029082P04AtanSeries.lo = N3.frac (17982614209559510118117875689806577930090382634556761165171293928068791808054052827427490840055502953663290702763706951711952752278377573809259325723956357525949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b346f82a8cbc5254
  have hBridge52 : q11EdgeS002G029082P04AtanSeries.hi = N3.frac (17982614209718108879246956217571572313547743213522857429641629559233881711882234666199734617865296657760228094676610273292676283474556223035725701450210804076099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ad4b8221395a958
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (17982614209559510118117875689806577930090382634556761165171293928068791808054052827427490840055502953663290702763706951711952752278377573809259325723956357525949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17982614209559510118117875689806577930090382634556761165171293928068791808054052827427490840055502953663290702763706951711952752278377573809259325723956357525949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanH0) - ((q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanP6) / (13 : Rat))) = q11EdgeS002G029082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (17982614209718108879246956217571572313547743213522857429641629559233881711882234666199734617865296657760228094676610273292676283474556223035725701450210804076099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17982614209718108879246956217571572313547743213522857429641629559233881711882234666199734617865296657760228094676610273292676283474556223035725701450210804076099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanH0) + ((q11EdgeS002G029082P04AtanDown * q11EdgeS002G029082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G029082P04AtanUp - q11EdgeS002G029082P04AtanDown)) = q11EdgeS002G029082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b395285590f69adf : q11EdgeS002G029082P04AtanShifted.lo = N3.frac (17982614209559510118117875689806577930090382634556761165171293928068791808054052827427490840055502953663290702763706951711952752278377573809259325723956357525949) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e4aeb134b54dc621 : q11EdgeS002G029082P04AtanShifted.hi = N3.frac (17982614209718108879246956217571572313547743213522857429641629559233881711882234666199734617865296657760228094676610273292676283474556223035725701450210804076099) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P04AtanShifted_exact : atanS q11EdgeS002G029082P04AtanReduced = q11EdgeS002G029082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G029082P04AtanReduced q11EdgeS002G029082P04AtanRatio q11EdgeS002G029082P04AtanIndex q11EdgeS002G029082P04AtanSeries q11EdgeS002G029082P04AtanShifted
    q11EdgeS002G029082P04AtanIndex_exact q11EdgeS002G029082P04AtanRatio_exact q11EdgeS002G029082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P04AtanSeries.lo = N3.frac (17982614209559510118117875689806577930090382634556761165171293928068791808054052827427490840055502953663290702763706951711952752278377573809259325723956357525949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b346f82a8cbc5254
  have hBridge5 : q11EdgeS002G029082P04AtanSeries.hi = N3.frac (17982614209718108879246956217571572313547743213522857429641629559233881711882234666199734617865296657760228094676610273292676283474556223035725701450210804076099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ad4b8221395a958
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17982614209559510118117875689806577930090382634556761165171293928068791808054052827427490840055502953663290702763706951711952752278377573809259325723956357525949 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17982614209559510118117875689806577930090382634556761165171293928068791808054052827427490840055502953663290702763706951711952752278377573809259325723956357525949 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G029082P04AtanSeries.lo) = N3.frac (17982614209559510118117875689806577930090382634556761165171293928068791808054052827427490840055502953663290702763706951711952752278377573809259325723956357525949) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17982614209718108879246956217571572313547743213522857429641629559233881711882234666199734617865296657760228094676610273292676283474556223035725701450210804076099 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17982614209718108879246956217571572313547743213522857429641629559233881711882234666199734617865296657760228094676610273292676283474556223035725701450210804076099 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G029082P04AtanSeries.hi) = N3.frac (17982614209718108879246956217571572313547743213522857429641629559233881711882234666199734617865296657760228094676610273292676283474556223035725701450210804076099) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G029082P04AtanShifted.lo = N3.frac (17982614209559510118117875689806577930090382634556761165171293928068791808054052827427490840055502953663290702763706951711952752278377573809259325723956357525949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b395285590f69adf
  have hBridge17 : q11EdgeS002G029082P04AtanShifted.hi = N3.frac (17982614209718108879246956217571572313547743213522857429641629559233881711882234666199734617865296657760228094676610273292676283474556223035725701450210804076099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4aeb134b54dc621
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (17982614209559510118117875689806577930090382634556761165171293928068791808054052827427490840055502953663290702763706951711952752278377573809259325723956357525949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17982614209559510118117875689806577930090382634556761165171293928068791808054052827427490840055502953663290702763706951711952752278377573809259325723956357525949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G029082P04AtanSeries.lo) = q11EdgeS002G029082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (17982614209718108879246956217571572313547743213522857429641629559233881711882234666199734617865296657760228094676610273292676283474556223035725701450210804076099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17982614209718108879246956217571572313547743213522857429641629559233881711882234666199734617865296657760228094676610273292676283474556223035725701450210804076099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G029082P04AtanSeries.hi) = q11EdgeS002G029082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G029082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b3063a6938a85060 : q11EdgeS002G029082P04AtanPositive.lo = N3.frac (4289283449419094684776046739611707843974773906888808837776103264818130118156081057255887628255620463122648397451374774741179062172403034090047202045674717571752346647845218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_55bea545f0f09203 : q11EdgeS002G029082P04AtanPositive.hi = N3.frac (4289283449422119716092844807739653794864089700549976929705540709770188488445761840624375477673310020126939724726591666462010061776871413823174257702105391878650339597539530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P04AtanPositive_exact : atanP q11EdgeS002G029082P04AtanMagnitude = q11EdgeS002G029082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G029082P04AtanMagnitude q11EdgeS002G029082P04AtanReduced q11EdgeS002G029082P04AtanShifted q11EdgeS002G029082P04AtanPositive
    q11EdgeS002G029082P04AtanReduced_exact q11EdgeS002G029082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P04AtanMagnitude = N3.frac (32226961159500607411) (3765237321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt7 : (1 : Int) * 3765237321875000000 < (32226961159500607411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28461723837625607410 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G029082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G029082P04AtanShifted.lo = N3.frac (17982614209559510118117875689806577930090382634556761165171293928068791808054052827427490840055502953663290702763706951711952752278377573809259325723956357525949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b395285590f69adf
  have hBridge24 : q11EdgeS002G029082P04AtanShifted.hi = N3.frac (17982614209718108879246956217571572313547743213522857429641629559233881711882234666199734617865296657760228094676610273292676283474556223035725701450210804076099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4aeb134b54dc621
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17982614209718108879246956217571572313547743213522857429641629559233881711882234666199734617865296657760228094676610273292676283474556223035725701450210804076099 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4289283449419094684776046739611707843974773906888808837776103264818130118156081057255887628255620463122648397451374774741179062172403034090047202045674717571752346647845218057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082P04AtanShifted.hi) = N3.frac (4289283449419094684776046739611707843974773906888808837776103264818130118156081057255887628255620463122648397451374774741179062172403034090047202045674717571752346647845218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17982614209559510118117875689806577930090382634556761165171293928068791808054052827427490840055502953663290702763706951711952752278377573809259325723956357525949 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4289283449422119716092844807739653794864089700549976929705540709770188488445761840624375477673310020126939724726591666462010061776871413823174257702105391878650339597539530999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082P04AtanShifted.lo) = N3.frac (4289283449422119716092844807739653794864089700549976929705540709770188488445761840624375477673310020126939724726591666462010061776871413823174257702105391878650339597539530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G029082P04AtanPositive.lo = N3.frac (4289283449419094684776046739611707843974773906888808837776103264818130118156081057255887628255620463122648397451374774741179062172403034090047202045674717571752346647845218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3063a6938a85060
  have hBridge46 : q11EdgeS002G029082P04AtanPositive.hi = N3.frac (4289283449422119716092844807739653794864089700549976929705540709770188488445761840624375477673310020126939724726591666462010061776871413823174257702105391878650339597539530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55bea545f0f09203
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4289283449419094684776046739611707843974773906888808837776103264818130118156081057255887628255620463122648397451374774741179062172403034090047202045674717571752346647845218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4289283449419094684776046739611707843974773906888808837776103264818130118156081057255887628255620463122648397451374774741179062172403034090047202045674717571752346647845218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082P04AtanShifted.hi) = q11EdgeS002G029082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4289283449422119716092844807739653794864089700549976929705540709770188488445761840624375477673310020126939724726591666462010061776871413823174257702105391878650339597539530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4289283449422119716092844807739653794864089700549976929705540709770188488445761840624375477673310020126939724726591666462010061776871413823174257702105391878650339597539530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082P04AtanShifted.lo) = q11EdgeS002G029082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G029082P04AtanValue_exact : atanI q11EdgeS002G029082P04AtanArgument = q11EdgeS002G029082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G029082P04AtanArgument q11EdgeS002G029082P04AtanMagnitude q11EdgeS002G029082P04AtanPositive q11EdgeS002G029082P04AtanValue
    q11EdgeS002G029082P04AtanMagnitude_exact q11EdgeS002G029082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P04AtanArgument = N3.frac (32226961159500607411) (3765237321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt7 : (0 : Int) * 3765237321875000000 ≤ (32226961159500607411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32226961159500607411 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G029082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082P04AtanPositive.lo = N3.frac (4289283449419094684776046739611707843974773906888808837776103264818130118156081057255887628255620463122648397451374774741179062172403034090047202045674717571752346647845218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3063a6938a85060
  have hBridge10 : q11EdgeS002G029082P04AtanPositive.hi = N3.frac (4289283449422119716092844807739653794864089700549976929705540709770188488445761840624375477673310020126939724726591666462010061776871413823174257702105391878650339597539530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55bea545f0f09203
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1599227150817 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4289283449419094684776046739611707843974773906888808837776103264818130118156081057255887628255620463122648397451374774741179062172403034090047202045674717571752346647845218057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2418644462284989967598268176799471308428861860838748165198169308161850502849811758482207351733178518190305318451400065126787720343983827609442596479291766720112748749737951232 rfl
  have hInt13 : (4289283449419094684776046739611707843974773906888808837776103264818130118156081057255887628255620463122648397451374774741179062172403034090047202045674717571752346647845218057 : Int) * 1099511627776 < ((1599227150817 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 530353136368644243096614421072512767803110958441448903647327885355956434331159548012130674443228536986928495279118802845416106078204322992301074025977071679887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G029082P04AtanPositive.lo) = N3.frac (1599227150817) 1099511627776 := root129_rdn_cert (1599227150817 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1599227150819 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4289283449422119716092844807739653794864089700549976929705540709770188488445761840624375477673310020126939724726591666462010061776871413823174257702105391878650339597539530999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2795703970837376376553383076587250327493160400446324727556765113616718342581744188909287876381470932706342864142911339664824257413613112435937835248735741625878453218101428223 rfl
  have hInt17 : (4289283449422119716092844807739653794864089700549976929705540709770188488445761840624375477673310020126939724726591666462010061776871413823174257702105391878650339597539530999 : Int) * 1099511627776 ≤ (1599227150819 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 153293627816257834141499521284733748738812418833872341288732079901088594599227117585050149794936122470890949587607528307379569008575038165805835256533096774121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G029082P04AtanPositive.hi) = N3.frac (1599227150819) 1099511627776 := root129_rup_cert (1599227150819 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G029082P04AtanValue.lo = N3.frac (1599227150817) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G029082P04AtanValue.hi = N3.frac (1599227150819) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1599227150817 : Int) * 1099511627776 = (1599227150817 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G029082P04AtanPositive.lo) = q11EdgeS002G029082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1599227150819 : Int) * 1099511627776 = (1599227150819 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G029082P04AtanPositive.hi) = q11EdgeS002G029082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G029082P04 : EV := ⟨⟨((-593685806083 : Rat) / 1099511627776), ((-148421451119 : Rat) / 274877906944)⟩, ⟨((1100621784089 : Rat) / 2199023255552), ((1100621786049 : Rat) / 2199023255552)⟩, ⟨((1599227150817 : Rat) / 1099511627776), ((1599227150819 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G029082P04AtU_exact : edge q11EdgeS002G029082P04U q11EdgeS002G029082Y = q11EdgeS002G029082P04 := by
  refine q11Edge082_exact q11EdgeS002G029082P04U q11EdgeS002G029082Y q11EdgeS002G029082P04LogArgument q11EdgeS002G029082P04AtanArgument q11EdgeS002G029082P04LogValue q11EdgeS002G029082P04AtanValue q11EdgeS002G029082P04
    q11EdgeS002G029082P04LogArgument_exact q11EdgeS002G029082P04AtanArgument_exact q11EdgeS002G029082P04LogValue_exact q11EdgeS002G029082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P04U = N3.frac (32226961159500607411) (19669665174960445000) := rfl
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
  have hInt18 : (0 : Int) * 19669665174960445000 ≤ (32226961159500607411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32226961159500607411 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G029082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3933933034992089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3933933034992088 rfl
  have hInt22 : (0 : Int) * 3933933034992089 ≤ (753047464375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 753047464375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G029082P04LogValue.lo = N3.frac (1100621784089) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G029082P04LogValue.hi = N3.frac (1100621786049) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1100621784089 : Int) * (2199023255552 : Int) = (1100621784089 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P04LogValue.lo) = N3.frac (1100621784089) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1100621786049 : Int) * (2199023255552 : Int) = (1100621786049 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P04LogValue.hi) = N3.frac (1100621786049) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G029082P04AtanValue.lo = N3.frac (1599227150817) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G029082P04AtanValue.hi = N3.frac (1599227150819) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1100621784089 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1098401471463 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1098401471463) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43254051148659317436726640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (32226961159500607411 : Int) * (-1098401471463 : Int) * (43254051148659317436726640640000 : Int) = (-35398141558376415822484682812293 : Int) * 19669665174960445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P04LogValue.lo) - (1 : Rat))) = N3.frac (-35398141558376415822484682812293) (43254051148659317436726640640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (540675639358241467959083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (753047464375000 : Int) * (1599227150817 : Int) * (540675639358241467959083008 : Int) = (150536743860299694955546875 : Int) * 3933933034992089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G029082Y * q11EdgeS002G029082P04AtanValue.lo) = N3.frac (150536743860299694955546875) (540675639358241467959083008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43254051148659317436726640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (540675639358241467959083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43254051148659317436726640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-35398141558376415822484682812293 : Int) * 540675639358241467959083008 + (150536743860299694955546875 : Int) * 43254051148659317436726640640000) * (43254051148659317436726640640000 : Int) = (-23355202049552440226040932812293 : Int) * 43254051148659317436726640640000 * 540675639358241467959083008 := rfl
  have hBridge57 : ((q11EdgeS002G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P04AtanValue.lo)) = N3.frac (-23355202049552440226040932812293) (43254051148659317436726640640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1100621786049 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1098401469503 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1098401469503) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43254051148659317436726640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (32226961159500607411 : Int) * (-1098401469503 : Int) * (43254051148659317436726640640000 : Int) = (-35398141495211571949863492286733 : Int) * 19669665174960445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P04LogValue.hi) - (1 : Rat))) = N3.frac (-35398141495211571949863492286733) (43254051148659317436726640640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (540675639358241467959083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (753047464375000 : Int) * (1599227150819 : Int) * (540675639358241467959083008 : Int) = (150536743860487956821640625 : Int) * 3933933034992089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G029082Y * q11EdgeS002G029082P04AtanValue.hi) = N3.frac (150536743860487956821640625) (540675639358241467959083008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43254051148659317436726640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (540675639358241467959083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43254051148659317436726640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-35398141495211571949863492286733 : Int) * 540675639358241467959083008 + (150536743860487956821640625 : Int) * 43254051148659317436726640640000) * (43254051148659317436726640640000 : Int) = (-23355201986372535404132242286733 : Int) * 43254051148659317436726640640000 * 540675639358241467959083008 := rfl
  have hBridge77 : ((q11EdgeS002G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P04AtanValue.hi)) = N3.frac (-23355201986372535404132242286733) (43254051148659317436726640640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43254051148659317436726640640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-593685806083 : Int) * 43254051148659317436726640640000 ≤ (-23355202049552440226040932812293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6343971964425576829341120069632 rfl
  have hInt80 : (-23355202049552440226040932812293 : Int) * 1099511627776 < ((-593685806083 : Int)+1) * 43254051148659317436726640640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36910079184233740607385520570367 rfl
  have hBridge81 : (rdn ((q11EdgeS002G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P04AtanValue.lo))) = N3.frac (-593685806083) 1099511627776 := root129_rdn_cert (-593685806083 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43254051148659317436726640640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-593685804476 : Int)-1) * 43254051148659317436726640640000 < (-23355201986372535404132242286733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7377820687137480445460786184191 rfl
  have hInt84 : (-23355201986372535404132242286733 : Int) * 1099511627776 ≤ (-593685804476 : Int) * 43254051148659317436726640640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35876230461521836991265854455808 rfl
  have hBridge85 : (rup ((q11EdgeS002G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P04AtanValue.hi))) = N3.frac (-593685804476) 1099511627776 := root129_rup_cert (-593685804476 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G029082P04.g.lo = N3.frac (-593685806083) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-593685806083 : Int) * 1099511627776 = (-593685806083 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P04AtanValue.lo))) = q11EdgeS002G029082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G029082P04.g.hi = N3.frac (-148421451119) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-593685804476 : Int) * 274877906944 = (-148421451119 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P04AtanValue.hi))) = q11EdgeS002G029082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G029082P04.l.lo = N3.frac (1100621784089) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1100621784089 : Int) * 2199023255552 = (1100621784089 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P04LogValue.lo) = q11EdgeS002G029082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G029082P04.l.hi = N3.frac (1100621786049) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1100621786049 : Int) * 2199023255552 = (1100621786049 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P04LogValue.hi) = q11EdgeS002G029082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G029082P04.a.lo = N3.frac (1599227150817) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1599227150817 : Int) * 1099511627776 = (1599227150817 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G029082P04AtanValue.lo = q11EdgeS002G029082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G029082P04.a.hi = N3.frac (1599227150819) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1599227150819 : Int) * 1099511627776 = (1599227150819 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G029082P04AtanValue.hi = q11EdgeS002G029082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G029082P04_exact : edge (q11EdgeS002G029082X - pinnedEdge 4) q11EdgeS002G029082Y = q11EdgeS002G029082P04 := by
  rw [q11EdgeS002G029082P04U_exact]
  exact q11EdgeS002G029082P04AtU_exact

end Li2Lean.P0.Q11Data
end
