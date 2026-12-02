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
def q11EdgeS002G029082P06U : Rat := ((27309544865760496161 : Rat) / 19669665174960445000)
def q11EdgeS002G029082P06LogArgument : Rat := ((759988252865025898636073505940895737921 : Rat) / 386895728095051713413007314598025000000)
def q11EdgeS002G029082P06AtanArgument : Rat := ((27309544865760496161 : Rat) / 3765237321875000000)
theorem q11EdgeS002G029082P06U_exact : q11EdgeS002G029082X - pinnedEdge 6 = q11EdgeS002G029082P06U := by
  have hBridge1 : q11EdgeS002G029082X = N3.frac (46979210040720941161) (19669665174960445000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46979210040720941161 : Int) * 32 - (32 : Int) * 19669665174960445000) * (19669665174960445000 : Int) = (27309544865760496161 : Int) * 19669665174960445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G029082X - pinnedEdge 6) = N3.frac (27309544865760496161) (19669665174960445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G029082P06U = N3.frac (27309544865760496161) (19669665174960445000) := rfl
  have hInt9 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27309544865760496161 : Int) * 19669665174960445000 = (27309544865760496161 : Int) * 19669665174960445000 := rfl
  have hBridge12 : (q11EdgeS002G029082X - pinnedEdge 6) = q11EdgeS002G029082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G029082P06LogArgument_exact : q11EdgeS002G029082P06U ^ 2 + q11EdgeS002G029082Y ^ 2 = q11EdgeS002G029082P06LogArgument := by
  have hBridge1 : q11EdgeS002G029082P06U = N3.frac (27309544865760496161) (19669665174960445000) := rfl
  have hInt2 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27309544865760496161 : Int) * (27309544865760496161 : Int) * (386895728095051713413007314598025000000 : Int) = (745811240774985476282557880940895737921 : Int) * 19669665174960445000 * 19669665174960445000 := rfl
  have hBridge6 : (q11EdgeS002G029082P06U * q11EdgeS002G029082P06U) = N3.frac (745811240774985476282557880940895737921) (386895728095051713413007314598025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P06U ^ 2) = (q11EdgeS002G029082P06U * q11EdgeS002G029082P06U) := pow_two q11EdgeS002G029082P06U
  have hBridge8 : (q11EdgeS002G029082P06U ^ 2) = N3.frac (745811240774985476282557880940895737921) (386895728095051713413007314598025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((745811240774985476282557880940895737921 : Int) * 15475829123802068536520292583921 + (567080483601616894140625000000 : Int) * 386895728095051713413007314598025000000) * (386895728095051713413007314598025000000 : Int) = (759988252865025898636073505940895737921 : Int) * 386895728095051713413007314598025000000 * 15475829123802068536520292583921 := rfl
  have hBridge21 : ((q11EdgeS002G029082P06U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = N3.frac (759988252865025898636073505940895737921) (386895728095051713413007314598025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G029082P06LogArgument = N3.frac (759988252865025898636073505940895737921) (386895728095051713413007314598025000000) := rfl
  have hInt23 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (759988252865025898636073505940895737921 : Int) * 386895728095051713413007314598025000000 = (759988252865025898636073505940895737921 : Int) * 386895728095051713413007314598025000000 := rfl
  have hBridge26 : ((q11EdgeS002G029082P06U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = q11EdgeS002G029082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G029082P06AtanArgument_exact : q11EdgeS002G029082P06U / q11EdgeS002G029082Y = q11EdgeS002G029082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G029082P06U = N3.frac (27309544865760496161) (19669665174960445000) := rfl
  have hBridge2 : q11EdgeS002G029082Y = N3.frac (753047464375000) (3933933034992089) := rfl
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (753047464375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27309544865760496161 : Int) * 3933933034992089 * (3765237321875000000 : Int) = (27309544865760496161 : Int) * 19669665174960445000 * (753047464375000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G029082P06U / q11EdgeS002G029082Y) = N3.frac (27309544865760496161) (3765237321875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G029082P06AtanArgument = N3.frac (27309544865760496161) (3765237321875000000) := rfl
  have hInt10 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27309544865760496161 : Int) * 3765237321875000000 = (27309544865760496161 : Int) * 3765237321875000000 := rfl
  have hBridge13 : (q11EdgeS002G029082P06U / q11EdgeS002G029082Y) = q11EdgeS002G029082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G029082P06LogK : Int := 1
def q11EdgeS002G029082P06LogDown : Rat := ((539949048489 : Rat) / 549755813888)
def q11EdgeS002G029082P06LogUp : Rat := ((1079898096979 : Rat) / 1099511627776)
def q11EdgeS002G029082P06LogY : Rat := ((-9806765399 : Rat) / 1089704862377)
theorem q11EdgeS002G029082P06LogK_exact : logRed q11EdgeS002G029082P06LogArgument = q11EdgeS002G029082P06LogK := by
  have hBridge1 : q11EdgeS002G029082P06LogArgument = N3.frac (759988252865025898636073505940895737921) (386895728095051713413007314598025000000) := rfl
  have hInt2 : (386895728095051713413007314598025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-102347044983905101635239070408171139519 : Int) * 759988252865025898636073505940895737921 + (201042674433734766416280882049474994438 : Int) * 386895728095051713413007314598025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G029082P06LogArgument.num = (759988252865025898636073505940895737921 : Int) ∧ q11EdgeS002G029082P06LogArgument.den = (386895728095051713413007314598025000000 : Nat) := N3.canonical hInt2 (-102347044983905101635239070408171139519) (201042674433734766416280882049474994438) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 759988252865025898636073505940895737921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (759988252865025898636073505940895737921 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 759988252865025898636073505940895737921 = 129 := N3.log2 hInt5 hInt6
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
  have hInt21 : (759988252865025898636073505940895737921 : Int) * 1 * (773791456190103426826014629196050000000 : Int) = (759988252865025898636073505940895737921 : Int) * 386895728095051713413007314598025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G029082P06LogArgument / pow2z (1 : Int)) = N3.frac (759988252865025898636073505940895737921) (773791456190103426826014629196050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (773791456190103426826014629196050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 773791456190103426826014629196049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (759988252865025898636073505940895737921 : Int) * 3 ≤ (4 : Int) * 773791456190103426826014629196050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 815201066165336011395837998961512786237 rfl
  have hBridge42 : (q11EdgeS002G029082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (773791456190103426826014629196050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 773791456190103426826014629196049999999 rfl
  have hInt45 : (2 : Int) * 773791456190103426826014629196050000000 ≤ (759988252865025898636073505940895737921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 732381846214870842256191259430587213763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G029082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G029082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G029082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 759988252865025898636073505940895737921 : Int) - (Nat.log2 386895728095051713413007314598025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G029082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G029082P06LogDown_exact : rdn (q11EdgeS002G029082P06LogArgument / pow2z q11EdgeS002G029082P06LogK) = q11EdgeS002G029082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G029082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G029082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G029082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P06LogArgument = N3.frac (759988252865025898636073505940895737921) (386895728095051713413007314598025000000) := rfl
  have hInt10 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (773791456190103426826014629196050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (759988252865025898636073505940895737921 : Int) * 1 * (773791456190103426826014629196050000000 : Int) = (759988252865025898636073505940895737921 : Int) * 386895728095051713413007314598025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P06LogArgument / pow2z q11EdgeS002G029082P06LogK) = N3.frac (759988252865025898636073505940895737921) (773791456190103426826014629196050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (773791456190103426826014629196050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1079898096978 : Int) * 773791456190103426826014629196050000000 ≤ (759988252865025898636073505940895737921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 734772603336685977458766174482500093696 rfl
  have hInt18 : (759988252865025898636073505940895737921 : Int) * 1099511627776 < ((1079898096978 : Int)+1) * 773791456190103426826014629196050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39018852853417449367248454713549906303 rfl
  have hBridge19 : (rdn (q11EdgeS002G029082P06LogArgument / pow2z q11EdgeS002G029082P06LogK)) = N3.frac (1079898096978) 1099511627776 := root129_rdn_cert (1079898096978 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G029082P06LogDown = N3.frac (539949048489) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1079898096978 : Int) * 549755813888 = (539949048489 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G029082P06LogArgument / pow2z q11EdgeS002G029082P06LogK)) = q11EdgeS002G029082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G029082P06LogUp_exact : rup (q11EdgeS002G029082P06LogArgument / pow2z q11EdgeS002G029082P06LogK) = q11EdgeS002G029082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G029082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G029082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G029082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P06LogArgument = N3.frac (759988252865025898636073505940895737921) (386895728095051713413007314598025000000) := rfl
  have hInt10 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (773791456190103426826014629196050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (759988252865025898636073505940895737921 : Int) * 1 * (773791456190103426826014629196050000000 : Int) = (759988252865025898636073505940895737921 : Int) * 386895728095051713413007314598025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P06LogArgument / pow2z q11EdgeS002G029082P06LogK) = N3.frac (759988252865025898636073505940895737921) (773791456190103426826014629196050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (773791456190103426826014629196050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1079898096979 : Int)-1) * 773791456190103426826014629196050000000 < (759988252865025898636073505940895737921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734772603336685977458766174482500093695 rfl
  have hInt18 : (759988252865025898636073505940895737921 : Int) * 1099511627776 ≤ (1079898096979 : Int) * 773791456190103426826014629196050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39018852853417449367248454713549906304 rfl
  have hBridge19 : (rup (q11EdgeS002G029082P06LogArgument / pow2z q11EdgeS002G029082P06LogK)) = N3.frac (1079898096979) 1099511627776 := root129_rup_cert (1079898096979 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G029082P06LogUp = N3.frac (1079898096979) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1079898096979 : Int) * 1099511627776 = (1079898096979 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G029082P06LogArgument / pow2z q11EdgeS002G029082P06LogK)) = q11EdgeS002G029082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G029082P06LogY_exact : logCoordinate q11EdgeS002G029082P06LogDown = q11EdgeS002G029082P06LogY := by
  have hBridge1 : q11EdgeS002G029082P06LogDown = N3.frac (539949048489) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((539949048489 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-9806765399 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G029082P06LogDown - (1 : Rat)) = N3.frac (-9806765399) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((539949048489 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1089704862377 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G029082P06LogDown + (1 : Rat)) = N3.frac (1089704862377) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-9806765399 : Int) * 549755813888 * (1089704862377 : Int) = (-9806765399 : Int) * 549755813888 * (1089704862377 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G029082P06LogDown - (1 : Rat)) / (q11EdgeS002G029082P06LogDown + (1 : Rat))) = N3.frac (-9806765399) (1089704862377) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G029082P06LogDown = ((q11EdgeS002G029082P06LogDown - (1 : Rat)) / (q11EdgeS002G029082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G029082P06LogDown = N3.frac (-9806765399) (1089704862377) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G029082P06LogY = N3.frac (-9806765399) (1089704862377) := rfl
  have hInt23 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-9806765399 : Int) * 1089704862377 = (-9806765399 : Int) * 1089704862377 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G029082P06LogDown = q11EdgeS002G029082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G029082P06LogH0 : Rat := ((8180952133315807312930638682312112737195978081403683410147533679603683310657477661084046555613580927821522587294255409390892 : Rat) / 8180731268889542623460660153960803291714357981498926820479426657049484099852431477120586339440221560501385915022463323213785)
def q11EdgeS002G029082P06LogH1 : Rat := ((2296540979134945572220496350610814323167379289874934053016684013956172766204164074033148337965932707 : Rat) / 6889288138122008122768313715946862330425060510084984614881739370804989079140750049681999403796382665)
def q11EdgeS002G029082P06LogH2 : Rat := ((1160410612978496258011255576776794105837756206526564139374243639604441446752 : Rat) / 5801717412545096982170776530791014075696565202797238553260562535560875827385)
def q11EdgeS002G029082P06LogH3 : Rat := ((139604079035726301440948427921505415432617775810255 : Rat) / 977166994911161705173943189926627498714558342992213)
def q11EdgeS002G029082P06LogH4 : Rat := ((13062889111797160823654228 : Rat) / 117558212021719574498922771)
def q11EdgeS002G029082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082P06LogP1 : Rat := ((96172647591023629201 : Rat) / 1187456687088076510090129)
def q11EdgeS002G029082P06LogP2 : Rat := ((9249178144667223068922260367921139898401 : Rat) / 1410053383710190050756050779114902595547703236641)
def q11EdgeS002G029082P06LogP3 : Rat := ((889517950213678610865511199431233189671536859968799436807601 : Rat) / 1674377319637834626889112995899282561528590246117529164000162347925216689)
def q11EdgeS002G029082P06LogP4 : Rat := ((85547296351789814788941939083809251136922687171862683359899796658760204602356801 : Rat) / 1988250544912556456787392125814390282950955414165940725795595778010097858337878802217027244962881)
def q11EdgeS002G029082P06LogP5 : Rat := ((8227309984405543234060576159510777205112822766233060122511907030025014867832625883900466604924546001 : Rat) / 2360961405162927164057910578343666173654937368397958678349040882265363376580788305085306302868750811111511086586569501649)
def q11EdgeS002G029082P06LogP6 : Rat := ((791242183752344419837533044381637986514080315508419694852673617490431129274708345215844460867241074489242883278291375201 : Rat) / 2803539408517579426478749667982571446004225728366455625997673057271921150483931074373689577513324334577753873715486718310884814163644087604122721)
theorem q11EdgeS002G029082P06LogH6_exact : hsum (q11EdgeS002G029082P06LogY ^ 2) 6 0 = q11EdgeS002G029082P06LogH6 := by
  have hBridge1 : q11EdgeS002G029082P06LogY = N3.frac (-9806765399) (1089704862377) := rfl
  have hInt2 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9806765399 : Int) * (-9806765399 : Int) * (1187456687088076510090129 : Int) = (96172647591023629201 : Int) * 1089704862377 * 1089704862377 := rfl
  have hBridge6 : (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogY) = N3.frac (96172647591023629201) (1187456687088076510090129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P06LogY ^ 2) = (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogY) := pow_two q11EdgeS002G029082P06LogY
  have hBridge8 : (q11EdgeS002G029082P06LogY ^ 2) = N3.frac (96172647591023629201) (1187456687088076510090129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G029082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G029082P06LogH5_exact : hsum (q11EdgeS002G029082P06LogY ^ 2) 5 1 = q11EdgeS002G029082P06LogH5 := by
  have hBridge1 : q11EdgeS002G029082P06LogY = N3.frac (-9806765399) (1089704862377) := rfl
  have hInt2 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9806765399 : Int) * (-9806765399 : Int) * (1187456687088076510090129 : Int) = (96172647591023629201 : Int) * 1089704862377 * 1089704862377 := rfl
  have hBridge6 : (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogY) = N3.frac (96172647591023629201) (1187456687088076510090129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P06LogY ^ 2) = (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogY) := pow_two q11EdgeS002G029082P06LogY
  have hBridge8 : (q11EdgeS002G029082P06LogY ^ 2) = N3.frac (96172647591023629201) (1187456687088076510090129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96172647591023629201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1187456687088076510090129 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G029082P06LogY ^ 2) * q11EdgeS002G029082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082P06LogY ^ 2) * q11EdgeS002G029082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082P06LogY ^ 2) * q11EdgeS002G029082P06LogH6)) = q11EdgeS002G029082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P06LogY ^ 2) 5 0 q11EdgeS002G029082P06LogH6 q11EdgeS002G029082P06LogH5 q11EdgeS002G029082P06LogH6_exact hBridge32
theorem q11EdgeS002G029082P06LogH4_exact : hsum (q11EdgeS002G029082P06LogY ^ 2) 4 2 = q11EdgeS002G029082P06LogH4 := by
  have hBridge1 : q11EdgeS002G029082P06LogY = N3.frac (-9806765399) (1089704862377) := rfl
  have hInt2 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9806765399 : Int) * (-9806765399 : Int) * (1187456687088076510090129 : Int) = (96172647591023629201 : Int) * 1089704862377 * 1089704862377 := rfl
  have hBridge6 : (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogY) = N3.frac (96172647591023629201) (1187456687088076510090129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P06LogY ^ 2) = (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogY) := pow_two q11EdgeS002G029082P06LogY
  have hBridge8 : (q11EdgeS002G029082P06LogY ^ 2) = N3.frac (96172647591023629201) (1187456687088076510090129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P06LogH4 = N3.frac (13062889111797160823654228) (117558212021719574498922771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13062023557968841610991419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96172647591023629201 : Int) * (1 : Int) * (13062023557968841610991419 : Int) = (96172647591023629201 : Int) * 1187456687088076510090129 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G029082P06LogY ^ 2) * q11EdgeS002G029082P06LogH5) = N3.frac (96172647591023629201) (13062023557968841610991419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13062023557968841610991419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (117558212021719574498922771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13062023557968841610991419 + (96172647591023629201 : Int) * 9) * (117558212021719574498922771 : Int) = (13062889111797160823654228 : Int) * 9 * 13062023557968841610991419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082P06LogY ^ 2) * q11EdgeS002G029082P06LogH5)) = N3.frac (13062889111797160823654228) (117558212021719574498922771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (117558212021719574498922771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (117558212021719574498922771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13062889111797160823654228 : Int) * 117558212021719574498922771 = (13062889111797160823654228 : Int) * 117558212021719574498922771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082P06LogY ^ 2) * q11EdgeS002G029082P06LogH5)) = q11EdgeS002G029082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P06LogY ^ 2) 4 1 q11EdgeS002G029082P06LogH5 q11EdgeS002G029082P06LogH4 q11EdgeS002G029082P06LogH5_exact hBridge32
theorem q11EdgeS002G029082P06LogH3_exact : hsum (q11EdgeS002G029082P06LogY ^ 2) 3 3 = q11EdgeS002G029082P06LogH3 := by
  have hBridge1 : q11EdgeS002G029082P06LogY = N3.frac (-9806765399) (1089704862377) := rfl
  have hInt2 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9806765399 : Int) * (-9806765399 : Int) * (1187456687088076510090129 : Int) = (96172647591023629201 : Int) * 1089704862377 * 1089704862377 := rfl
  have hBridge6 : (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogY) = N3.frac (96172647591023629201) (1187456687088076510090129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P06LogY ^ 2) = (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogY) := pow_two q11EdgeS002G029082P06LogY
  have hBridge8 : (q11EdgeS002G029082P06LogY ^ 2) = N3.frac (96172647591023629201) (1187456687088076510090129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P06LogH3 = N3.frac (139604079035726301440948427921505415432617775810255) (977166994911161705173943189926627498714558342992213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P06LogH4 = N3.frac (13062889111797160823654228) (117558212021719574498922771) := rfl
  have hInt19 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (117558212021719574498922771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (139595284987308815024849027132375356959222620427459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96172647591023629201 : Int) * (13062889111797160823654228 : Int) * (139595284987308815024849027132375356959222620427459 : Int) = (1256292631069488014200112732865496199307911828 : Int) * 1187456687088076510090129 * 117558212021719574498922771 := rfl
  have hBridge23 : ((q11EdgeS002G029082P06LogY ^ 2) * q11EdgeS002G029082P06LogH4) = N3.frac (1256292631069488014200112732865496199307911828) (139595284987308815024849027132375356959222620427459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (139595284987308815024849027132375356959222620427459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (977166994911161705173943189926627498714558342992213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 139595284987308815024849027132375356959222620427459 + (1256292631069488014200112732865496199307911828 : Int) * 7) * (977166994911161705173943189926627498714558342992213 : Int) = (139604079035726301440948427921505415432617775810255 : Int) * 7 * 139595284987308815024849027132375356959222620427459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082P06LogY ^ 2) * q11EdgeS002G029082P06LogH4)) = N3.frac (139604079035726301440948427921505415432617775810255) (977166994911161705173943189926627498714558342992213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (977166994911161705173943189926627498714558342992213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (977166994911161705173943189926627498714558342992213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (139604079035726301440948427921505415432617775810255 : Int) * 977166994911161705173943189926627498714558342992213 = (139604079035726301440948427921505415432617775810255 : Int) * 977166994911161705173943189926627498714558342992213 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082P06LogY ^ 2) * q11EdgeS002G029082P06LogH4)) = q11EdgeS002G029082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P06LogY ^ 2) 3 2 q11EdgeS002G029082P06LogH4 q11EdgeS002G029082P06LogH3 q11EdgeS002G029082P06LogH4_exact hBridge32
theorem q11EdgeS002G029082P06LogH2_exact : hsum (q11EdgeS002G029082P06LogY ^ 2) 2 4 = q11EdgeS002G029082P06LogH2 := by
  have hBridge1 : q11EdgeS002G029082P06LogY = N3.frac (-9806765399) (1089704862377) := rfl
  have hInt2 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9806765399 : Int) * (-9806765399 : Int) * (1187456687088076510090129 : Int) = (96172647591023629201 : Int) * 1089704862377 * 1089704862377 := rfl
  have hBridge6 : (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogY) = N3.frac (96172647591023629201) (1187456687088076510090129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P06LogY ^ 2) = (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogY) := pow_two q11EdgeS002G029082P06LogY
  have hBridge8 : (q11EdgeS002G029082P06LogY ^ 2) = N3.frac (96172647591023629201) (1187456687088076510090129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P06LogH2 = N3.frac (1160410612978496258011255576776794105837756206526564139374243639604441446752) (5801717412545096982170776530791014075696565202797238553260562535560875827385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P06LogH3 = N3.frac (139604079035726301440948427921505415432617775810255) (977166994911161705173943189926627498714558342992213) := rfl
  have hInt19 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (977166994911161705173943189926627498714558342992213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1160343482509019396434155306158202815139313040559447710652112507112175165477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96172647591023629201 : Int) * (139604079035726301440948427921505415432617775810255 : Int) * (1160343482509019396434155306158202815139313040559447710652112507112175165477 : Int) = (13426093895372315420054123718258139688633193423285744426226498453256255 : Int) * 1187456687088076510090129 * 977166994911161705173943189926627498714558342992213 := rfl
  have hBridge23 : ((q11EdgeS002G029082P06LogY ^ 2) * q11EdgeS002G029082P06LogH3) = N3.frac (13426093895372315420054123718258139688633193423285744426226498453256255) (1160343482509019396434155306158202815139313040559447710652112507112175165477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1160343482509019396434155306158202815139313040559447710652112507112175165477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5801717412545096982170776530791014075696565202797238553260562535560875827385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1160343482509019396434155306158202815139313040559447710652112507112175165477 + (13426093895372315420054123718258139688633193423285744426226498453256255 : Int) * 5) * (5801717412545096982170776530791014075696565202797238553260562535560875827385 : Int) = (1160410612978496258011255576776794105837756206526564139374243639604441446752 : Int) * 5 * 1160343482509019396434155306158202815139313040559447710652112507112175165477 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082P06LogY ^ 2) * q11EdgeS002G029082P06LogH3)) = N3.frac (1160410612978496258011255576776794105837756206526564139374243639604441446752) (5801717412545096982170776530791014075696565202797238553260562535560875827385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5801717412545096982170776530791014075696565202797238553260562535560875827385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5801717412545096982170776530791014075696565202797238553260562535560875827385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1160410612978496258011255576776794105837756206526564139374243639604441446752 : Int) * 5801717412545096982170776530791014075696565202797238553260562535560875827385 = (1160410612978496258011255576776794105837756206526564139374243639604441446752 : Int) * 5801717412545096982170776530791014075696565202797238553260562535560875827385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082P06LogY ^ 2) * q11EdgeS002G029082P06LogH3)) = q11EdgeS002G029082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P06LogY ^ 2) 2 3 q11EdgeS002G029082P06LogH3 q11EdgeS002G029082P06LogH2 q11EdgeS002G029082P06LogH3_exact hBridge32
theorem q11EdgeS002G029082P06LogH1_exact : hsum (q11EdgeS002G029082P06LogY ^ 2) 1 5 = q11EdgeS002G029082P06LogH1 := by
  have hBridge1 : q11EdgeS002G029082P06LogY = N3.frac (-9806765399) (1089704862377) := rfl
  have hInt2 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9806765399 : Int) * (-9806765399 : Int) * (1187456687088076510090129 : Int) = (96172647591023629201 : Int) * 1089704862377 * 1089704862377 := rfl
  have hBridge6 : (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogY) = N3.frac (96172647591023629201) (1187456687088076510090129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P06LogY ^ 2) = (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogY) := pow_two q11EdgeS002G029082P06LogY
  have hBridge8 : (q11EdgeS002G029082P06LogY ^ 2) = N3.frac (96172647591023629201) (1187456687088076510090129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P06LogH1 = N3.frac (2296540979134945572220496350610814323167379289874934053016684013956172766204164074033148337965932707) (6889288138122008122768313715946862330425060510084984614881739370804989079140750049681999403796382665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P06LogH2 = N3.frac (1160410612978496258011255576776794105837756206526564139374243639604441446752) (5801717412545096982170776530791014075696565202797238553260562535560875827385) := rfl
  have hInt19 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5801717412545096982170776530791014075696565202797238553260562535560875827385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6889288138122008122768313715946862330425060510084984614881739370804989079140750049681999403796382665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96172647591023629201 : Int) * (1160410612978496258011255576776794105837756206526564139374243639604441446752 : Int) * (6889288138122008122768313715946862330425060510084984614881739370804989079140750049681999403796382665 : Int) = (111599760942864631058445295193546359025786513272514722770890354509739823914057472481870033805152 : Int) * 1187456687088076510090129 * 5801717412545096982170776530791014075696565202797238553260562535560875827385 := rfl
  have hBridge23 : ((q11EdgeS002G029082P06LogY ^ 2) * q11EdgeS002G029082P06LogH2) = N3.frac (111599760942864631058445295193546359025786513272514722770890354509739823914057472481870033805152) (6889288138122008122768313715946862330425060510084984614881739370804989079140750049681999403796382665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6889288138122008122768313715946862330425060510084984614881739370804989079140750049681999403796382665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6889288138122008122768313715946862330425060510084984614881739370804989079140750049681999403796382665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6889288138122008122768313715946862330425060510084984614881739370804989079140750049681999403796382665 + (111599760942864631058445295193546359025786513272514722770890354509739823914057472481870033805152 : Int) * 3) * (6889288138122008122768313715946862330425060510084984614881739370804989079140750049681999403796382665 : Int) = (2296540979134945572220496350610814323167379289874934053016684013956172766204164074033148337965932707 : Int) * 3 * 6889288138122008122768313715946862330425060510084984614881739370804989079140750049681999403796382665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082P06LogY ^ 2) * q11EdgeS002G029082P06LogH2)) = N3.frac (2296540979134945572220496350610814323167379289874934053016684013956172766204164074033148337965932707) (6889288138122008122768313715946862330425060510084984614881739370804989079140750049681999403796382665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6889288138122008122768313715946862330425060510084984614881739370804989079140750049681999403796382665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6889288138122008122768313715946862330425060510084984614881739370804989079140750049681999403796382665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2296540979134945572220496350610814323167379289874934053016684013956172766204164074033148337965932707 : Int) * 6889288138122008122768313715946862330425060510084984614881739370804989079140750049681999403796382665 = (2296540979134945572220496350610814323167379289874934053016684013956172766204164074033148337965932707 : Int) * 6889288138122008122768313715946862330425060510084984614881739370804989079140750049681999403796382665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082P06LogY ^ 2) * q11EdgeS002G029082P06LogH2)) = q11EdgeS002G029082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P06LogY ^ 2) 1 4 q11EdgeS002G029082P06LogH2 q11EdgeS002G029082P06LogH1 q11EdgeS002G029082P06LogH2_exact hBridge32
theorem q11EdgeS002G029082P06LogH0_exact : hsum (q11EdgeS002G029082P06LogY ^ 2) 0 6 = q11EdgeS002G029082P06LogH0 := by
  have hBridge1 : q11EdgeS002G029082P06LogY = N3.frac (-9806765399) (1089704862377) := rfl
  have hInt2 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9806765399 : Int) * (-9806765399 : Int) * (1187456687088076510090129 : Int) = (96172647591023629201 : Int) * 1089704862377 * 1089704862377 := rfl
  have hBridge6 : (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogY) = N3.frac (96172647591023629201) (1187456687088076510090129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P06LogY ^ 2) = (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogY) := pow_two q11EdgeS002G029082P06LogY
  have hBridge8 : (q11EdgeS002G029082P06LogY ^ 2) = N3.frac (96172647591023629201) (1187456687088076510090129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P06LogH0 = N3.frac (8180952133315807312930638682312112737195978081403683410147533679603683310657477661084046555613580927821522587294255409390892) (8180731268889542623460660153960803291714357981498926820479426657049484099852431477120586339440221560501385915022463323213785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P06LogH1 = N3.frac (2296540979134945572220496350610814323167379289874934053016684013956172766204164074033148337965932707) (6889288138122008122768313715946862330425060510084984614881739370804989079140750049681999403796382665) := rfl
  have hInt19 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6889288138122008122768313715946862330425060510084984614881739370804989079140750049681999403796382665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8180731268889542623460660153960803291714357981498926820479426657049484099852431477120586339440221560501385915022463323213785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96172647591023629201 : Int) * (2296540979134945572220496350610814323167379289874934053016684013956172766204164074033148337965932707 : Int) * (8180731268889542623460660153960803291714357981498926820479426657049484099852431477120586339440221560501385915022463323213785 : Int) = (220864426264689469978528351309445481620099904756589668107022554199210805046183963460216173359367320136672271792086177107 : Int) * 1187456687088076510090129 * 6889288138122008122768313715946862330425060510084984614881739370804989079140750049681999403796382665 := rfl
  have hBridge23 : ((q11EdgeS002G029082P06LogY ^ 2) * q11EdgeS002G029082P06LogH1) = N3.frac (220864426264689469978528351309445481620099904756589668107022554199210805046183963460216173359367320136672271792086177107) (8180731268889542623460660153960803291714357981498926820479426657049484099852431477120586339440221560501385915022463323213785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8180731268889542623460660153960803291714357981498926820479426657049484099852431477120586339440221560501385915022463323213785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8180731268889542623460660153960803291714357981498926820479426657049484099852431477120586339440221560501385915022463323213785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8180731268889542623460660153960803291714357981498926820479426657049484099852431477120586339440221560501385915022463323213785 + (220864426264689469978528351309445481620099904756589668107022554199210805046183963460216173359367320136672271792086177107 : Int) * 1) * (8180731268889542623460660153960803291714357981498926820479426657049484099852431477120586339440221560501385915022463323213785 : Int) = (8180952133315807312930638682312112737195978081403683410147533679603683310657477661084046555613580927821522587294255409390892 : Int) * 1 * 8180731268889542623460660153960803291714357981498926820479426657049484099852431477120586339440221560501385915022463323213785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082P06LogY ^ 2) * q11EdgeS002G029082P06LogH1)) = N3.frac (8180952133315807312930638682312112737195978081403683410147533679603683310657477661084046555613580927821522587294255409390892) (8180731268889542623460660153960803291714357981498926820479426657049484099852431477120586339440221560501385915022463323213785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8180731268889542623460660153960803291714357981498926820479426657049484099852431477120586339440221560501385915022463323213785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8180731268889542623460660153960803291714357981498926820479426657049484099852431477120586339440221560501385915022463323213785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8180952133315807312930638682312112737195978081403683410147533679603683310657477661084046555613580927821522587294255409390892 : Int) * 8180731268889542623460660153960803291714357981498926820479426657049484099852431477120586339440221560501385915022463323213785 = (8180952133315807312930638682312112737195978081403683410147533679603683310657477661084046555613580927821522587294255409390892 : Int) * 8180731268889542623460660153960803291714357981498926820479426657049484099852431477120586339440221560501385915022463323213785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082P06LogY ^ 2) * q11EdgeS002G029082P06LogH1)) = q11EdgeS002G029082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P06LogY ^ 2) 0 5 q11EdgeS002G029082P06LogH1 q11EdgeS002G029082P06LogH0 q11EdgeS002G029082P06LogH1_exact hBridge32
theorem q11EdgeS002G029082P06LogP0_exact : (q11EdgeS002G029082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G029082P06LogP0 := by
  have hBridge1 : q11EdgeS002G029082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G029082P06LogP1_exact : (q11EdgeS002G029082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G029082P06LogP1 := by
  have hBridge1 : q11EdgeS002G029082P06LogP1 = N3.frac (96172647591023629201) (1187456687088076510090129) := rfl
  have hBridge2 : q11EdgeS002G029082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082P06LogY = N3.frac (-9806765399) (1089704862377) := rfl
  have hInt4 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9806765399 : Int) * (-9806765399 : Int) * (1187456687088076510090129 : Int) = (96172647591023629201 : Int) * 1089704862377 * 1089704862377 := rfl
  have hBridge8 : (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogY) = N3.frac (96172647591023629201) (1187456687088076510090129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P06LogY ^ 2) = (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogY) := pow_two q11EdgeS002G029082P06LogY
  have hBridge10 : (q11EdgeS002G029082P06LogY ^ 2) = N3.frac (96172647591023629201) (1187456687088076510090129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (96172647591023629201 : Int) * (1187456687088076510090129 : Int) = (96172647591023629201 : Int) * 1 * 1187456687088076510090129 := rfl
  have hBridge15 : (q11EdgeS002G029082P06LogP0 * (q11EdgeS002G029082P06LogY ^ 2)) = N3.frac (96172647591023629201) (1187456687088076510090129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96172647591023629201 : Int) * 1187456687088076510090129 = (96172647591023629201 : Int) * 1187456687088076510090129 := rfl
  have hBridge19 : (q11EdgeS002G029082P06LogP0 * (q11EdgeS002G029082P06LogY ^ 2)) = q11EdgeS002G029082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P06LogY ^ 2) 0 q11EdgeS002G029082P06LogP0 q11EdgeS002G029082P06LogP1 q11EdgeS002G029082P06LogP0_exact hBridge19
theorem q11EdgeS002G029082P06LogP2_exact : (q11EdgeS002G029082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G029082P06LogP2 := by
  have hBridge1 : q11EdgeS002G029082P06LogP2 = N3.frac (9249178144667223068922260367921139898401) (1410053383710190050756050779114902595547703236641) := rfl
  have hBridge2 : q11EdgeS002G029082P06LogP1 = N3.frac (96172647591023629201) (1187456687088076510090129) := rfl
  have hBridge3 : q11EdgeS002G029082P06LogY = N3.frac (-9806765399) (1089704862377) := rfl
  have hInt4 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9806765399 : Int) * (-9806765399 : Int) * (1187456687088076510090129 : Int) = (96172647591023629201 : Int) * 1089704862377 * 1089704862377 := rfl
  have hBridge8 : (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogY) = N3.frac (96172647591023629201) (1187456687088076510090129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P06LogY ^ 2) = (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogY) := pow_two q11EdgeS002G029082P06LogY
  have hBridge10 : (q11EdgeS002G029082P06LogY ^ 2) = N3.frac (96172647591023629201) (1187456687088076510090129) := hBridge9.trans hBridge8
  have hInt11 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1410053383710190050756050779114902595547703236641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96172647591023629201 : Int) * (96172647591023629201 : Int) * (1410053383710190050756050779114902595547703236641 : Int) = (9249178144667223068922260367921139898401 : Int) * 1187456687088076510090129 * 1187456687088076510090129 := rfl
  have hBridge15 : (q11EdgeS002G029082P06LogP1 * (q11EdgeS002G029082P06LogY ^ 2)) = N3.frac (9249178144667223068922260367921139898401) (1410053383710190050756050779114902595547703236641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1410053383710190050756050779114902595547703236641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1410053383710190050756050779114902595547703236641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9249178144667223068922260367921139898401 : Int) * 1410053383710190050756050779114902595547703236641 = (9249178144667223068922260367921139898401 : Int) * 1410053383710190050756050779114902595547703236641 := rfl
  have hBridge19 : (q11EdgeS002G029082P06LogP1 * (q11EdgeS002G029082P06LogY ^ 2)) = q11EdgeS002G029082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P06LogY ^ 2) 1 q11EdgeS002G029082P06LogP1 q11EdgeS002G029082P06LogP2 q11EdgeS002G029082P06LogP1_exact hBridge19
theorem q11EdgeS002G029082P06LogP3_exact : (q11EdgeS002G029082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G029082P06LogP3 := by
  have hBridge1 : q11EdgeS002G029082P06LogP3 = N3.frac (889517950213678610865511199431233189671536859968799436807601) (1674377319637834626889112995899282561528590246117529164000162347925216689) := rfl
  have hBridge2 : q11EdgeS002G029082P06LogP2 = N3.frac (9249178144667223068922260367921139898401) (1410053383710190050756050779114902595547703236641) := rfl
  have hBridge3 : q11EdgeS002G029082P06LogY = N3.frac (-9806765399) (1089704862377) := rfl
  have hInt4 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9806765399 : Int) * (-9806765399 : Int) * (1187456687088076510090129 : Int) = (96172647591023629201 : Int) * 1089704862377 * 1089704862377 := rfl
  have hBridge8 : (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogY) = N3.frac (96172647591023629201) (1187456687088076510090129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P06LogY ^ 2) = (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogY) := pow_two q11EdgeS002G029082P06LogY
  have hBridge10 : (q11EdgeS002G029082P06LogY ^ 2) = N3.frac (96172647591023629201) (1187456687088076510090129) := hBridge9.trans hBridge8
  have hInt11 : (1410053383710190050756050779114902595547703236641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1674377319637834626889112995899282561528590246117529164000162347925216689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9249178144667223068922260367921139898401 : Int) * (96172647591023629201 : Int) * (1674377319637834626889112995899282561528590246117529164000162347925216689 : Int) = (889517950213678610865511199431233189671536859968799436807601 : Int) * 1410053383710190050756050779114902595547703236641 * 1187456687088076510090129 := rfl
  have hBridge15 : (q11EdgeS002G029082P06LogP2 * (q11EdgeS002G029082P06LogY ^ 2)) = N3.frac (889517950213678610865511199431233189671536859968799436807601) (1674377319637834626889112995899282561528590246117529164000162347925216689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1674377319637834626889112995899282561528590246117529164000162347925216689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1674377319637834626889112995899282561528590246117529164000162347925216689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (889517950213678610865511199431233189671536859968799436807601 : Int) * 1674377319637834626889112995899282561528590246117529164000162347925216689 = (889517950213678610865511199431233189671536859968799436807601 : Int) * 1674377319637834626889112995899282561528590246117529164000162347925216689 := rfl
  have hBridge19 : (q11EdgeS002G029082P06LogP2 * (q11EdgeS002G029082P06LogY ^ 2)) = q11EdgeS002G029082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P06LogY ^ 2) 2 q11EdgeS002G029082P06LogP2 q11EdgeS002G029082P06LogP3 q11EdgeS002G029082P06LogP2_exact hBridge19
theorem q11EdgeS002G029082P06LogP4_exact : (q11EdgeS002G029082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G029082P06LogP4 := by
  have hBridge1 : q11EdgeS002G029082P06LogP4 = N3.frac (85547296351789814788941939083809251136922687171862683359899796658760204602356801) (1988250544912556456787392125814390282950955414165940725795595778010097858337878802217027244962881) := rfl
  have hBridge2 : q11EdgeS002G029082P06LogP3 = N3.frac (889517950213678610865511199431233189671536859968799436807601) (1674377319637834626889112995899282561528590246117529164000162347925216689) := rfl
  have hBridge3 : q11EdgeS002G029082P06LogY = N3.frac (-9806765399) (1089704862377) := rfl
  have hInt4 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9806765399 : Int) * (-9806765399 : Int) * (1187456687088076510090129 : Int) = (96172647591023629201 : Int) * 1089704862377 * 1089704862377 := rfl
  have hBridge8 : (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogY) = N3.frac (96172647591023629201) (1187456687088076510090129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P06LogY ^ 2) = (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogY) := pow_two q11EdgeS002G029082P06LogY
  have hBridge10 : (q11EdgeS002G029082P06LogY ^ 2) = N3.frac (96172647591023629201) (1187456687088076510090129) := hBridge9.trans hBridge8
  have hInt11 : (1674377319637834626889112995899282561528590246117529164000162347925216689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1988250544912556456787392125814390282950955414165940725795595778010097858337878802217027244962881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (889517950213678610865511199431233189671536859968799436807601 : Int) * (96172647591023629201 : Int) * (1988250544912556456787392125814390282950955414165940725795595778010097858337878802217027244962881 : Int) = (85547296351789814788941939083809251136922687171862683359899796658760204602356801 : Int) * 1674377319637834626889112995899282561528590246117529164000162347925216689 * 1187456687088076510090129 := rfl
  have hBridge15 : (q11EdgeS002G029082P06LogP3 * (q11EdgeS002G029082P06LogY ^ 2)) = N3.frac (85547296351789814788941939083809251136922687171862683359899796658760204602356801) (1988250544912556456787392125814390282950955414165940725795595778010097858337878802217027244962881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1988250544912556456787392125814390282950955414165940725795595778010097858337878802217027244962881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1988250544912556456787392125814390282950955414165940725795595778010097858337878802217027244962881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85547296351789814788941939083809251136922687171862683359899796658760204602356801 : Int) * 1988250544912556456787392125814390282950955414165940725795595778010097858337878802217027244962881 = (85547296351789814788941939083809251136922687171862683359899796658760204602356801 : Int) * 1988250544912556456787392125814390282950955414165940725795595778010097858337878802217027244962881 := rfl
  have hBridge19 : (q11EdgeS002G029082P06LogP3 * (q11EdgeS002G029082P06LogY ^ 2)) = q11EdgeS002G029082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P06LogY ^ 2) 3 q11EdgeS002G029082P06LogP3 q11EdgeS002G029082P06LogP4 q11EdgeS002G029082P06LogP3_exact hBridge19
theorem q11EdgeS002G029082P06LogP5_exact : (q11EdgeS002G029082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G029082P06LogP5 := by
  have hBridge1 : q11EdgeS002G029082P06LogP5 = N3.frac (8227309984405543234060576159510777205112822766233060122511907030025014867832625883900466604924546001) (2360961405162927164057910578343666173654937368397958678349040882265363376580788305085306302868750811111511086586569501649) := rfl
  have hBridge2 : q11EdgeS002G029082P06LogP4 = N3.frac (85547296351789814788941939083809251136922687171862683359899796658760204602356801) (1988250544912556456787392125814390282950955414165940725795595778010097858337878802217027244962881) := rfl
  have hBridge3 : q11EdgeS002G029082P06LogY = N3.frac (-9806765399) (1089704862377) := rfl
  have hInt4 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9806765399 : Int) * (-9806765399 : Int) * (1187456687088076510090129 : Int) = (96172647591023629201 : Int) * 1089704862377 * 1089704862377 := rfl
  have hBridge8 : (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogY) = N3.frac (96172647591023629201) (1187456687088076510090129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P06LogY ^ 2) = (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogY) := pow_two q11EdgeS002G029082P06LogY
  have hBridge10 : (q11EdgeS002G029082P06LogY ^ 2) = N3.frac (96172647591023629201) (1187456687088076510090129) := hBridge9.trans hBridge8
  have hInt11 : (1988250544912556456787392125814390282950955414165940725795595778010097858337878802217027244962881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2360961405162927164057910578343666173654937368397958678349040882265363376580788305085306302868750811111511086586569501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85547296351789814788941939083809251136922687171862683359899796658760204602356801 : Int) * (96172647591023629201 : Int) * (2360961405162927164057910578343666173654937368397958678349040882265363376580788305085306302868750811111511086586569501649 : Int) = (8227309984405543234060576159510777205112822766233060122511907030025014867832625883900466604924546001 : Int) * 1988250544912556456787392125814390282950955414165940725795595778010097858337878802217027244962881 * 1187456687088076510090129 := rfl
  have hBridge15 : (q11EdgeS002G029082P06LogP4 * (q11EdgeS002G029082P06LogY ^ 2)) = N3.frac (8227309984405543234060576159510777205112822766233060122511907030025014867832625883900466604924546001) (2360961405162927164057910578343666173654937368397958678349040882265363376580788305085306302868750811111511086586569501649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2360961405162927164057910578343666173654937368397958678349040882265363376580788305085306302868750811111511086586569501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2360961405162927164057910578343666173654937368397958678349040882265363376580788305085306302868750811111511086586569501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8227309984405543234060576159510777205112822766233060122511907030025014867832625883900466604924546001 : Int) * 2360961405162927164057910578343666173654937368397958678349040882265363376580788305085306302868750811111511086586569501649 = (8227309984405543234060576159510777205112822766233060122511907030025014867832625883900466604924546001 : Int) * 2360961405162927164057910578343666173654937368397958678349040882265363376580788305085306302868750811111511086586569501649 := rfl
  have hBridge19 : (q11EdgeS002G029082P06LogP4 * (q11EdgeS002G029082P06LogY ^ 2)) = q11EdgeS002G029082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P06LogY ^ 2) 4 q11EdgeS002G029082P06LogP4 q11EdgeS002G029082P06LogP5 q11EdgeS002G029082P06LogP4_exact hBridge19
theorem q11EdgeS002G029082P06LogP6_exact : (q11EdgeS002G029082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G029082P06LogP6 := by
  have hBridge1 : q11EdgeS002G029082P06LogP6 = N3.frac (791242183752344419837533044381637986514080315508419694852673617490431129274708345215844460867241074489242883278291375201) (2803539408517579426478749667982571446004225728366455625997673057271921150483931074373689577513324334577753873715486718310884814163644087604122721) := rfl
  have hBridge2 : q11EdgeS002G029082P06LogP5 = N3.frac (8227309984405543234060576159510777205112822766233060122511907030025014867832625883900466604924546001) (2360961405162927164057910578343666173654937368397958678349040882265363376580788305085306302868750811111511086586569501649) := rfl
  have hBridge3 : q11EdgeS002G029082P06LogY = N3.frac (-9806765399) (1089704862377) := rfl
  have hInt4 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9806765399 : Int) * (-9806765399 : Int) * (1187456687088076510090129 : Int) = (96172647591023629201 : Int) * 1089704862377 * 1089704862377 := rfl
  have hBridge8 : (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogY) = N3.frac (96172647591023629201) (1187456687088076510090129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P06LogY ^ 2) = (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogY) := pow_two q11EdgeS002G029082P06LogY
  have hBridge10 : (q11EdgeS002G029082P06LogY ^ 2) = N3.frac (96172647591023629201) (1187456687088076510090129) := hBridge9.trans hBridge8
  have hInt11 : (2360961405162927164057910578343666173654937368397958678349040882265363376580788305085306302868750811111511086586569501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2803539408517579426478749667982571446004225728366455625997673057271921150483931074373689577513324334577753873715486718310884814163644087604122721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8227309984405543234060576159510777205112822766233060122511907030025014867832625883900466604924546001 : Int) * (96172647591023629201 : Int) * (2803539408517579426478749667982571446004225728366455625997673057271921150483931074373689577513324334577753873715486718310884814163644087604122721 : Int) = (791242183752344419837533044381637986514080315508419694852673617490431129274708345215844460867241074489242883278291375201 : Int) * 2360961405162927164057910578343666173654937368397958678349040882265363376580788305085306302868750811111511086586569501649 * 1187456687088076510090129 := rfl
  have hBridge15 : (q11EdgeS002G029082P06LogP5 * (q11EdgeS002G029082P06LogY ^ 2)) = N3.frac (791242183752344419837533044381637986514080315508419694852673617490431129274708345215844460867241074489242883278291375201) (2803539408517579426478749667982571446004225728366455625997673057271921150483931074373689577513324334577753873715486718310884814163644087604122721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2803539408517579426478749667982571446004225728366455625997673057271921150483931074373689577513324334577753873715486718310884814163644087604122721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2803539408517579426478749667982571446004225728366455625997673057271921150483931074373689577513324334577753873715486718310884814163644087604122721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (791242183752344419837533044381637986514080315508419694852673617490431129274708345215844460867241074489242883278291375201 : Int) * 2803539408517579426478749667982571446004225728366455625997673057271921150483931074373689577513324334577753873715486718310884814163644087604122721 = (791242183752344419837533044381637986514080315508419694852673617490431129274708345215844460867241074489242883278291375201 : Int) * 2803539408517579426478749667982571446004225728366455625997673057271921150483931074373689577513324334577753873715486718310884814163644087604122721 := rfl
  have hBridge19 : (q11EdgeS002G029082P06LogP5 * (q11EdgeS002G029082P06LogY ^ 2)) = q11EdgeS002G029082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P06LogY ^ 2) 5 q11EdgeS002G029082P06LogP5 q11EdgeS002G029082P06LogP6 q11EdgeS002G029082P06LogP5_exact hBridge19
def q11EdgeS002G029082P06LogPositive : QI := ⟨((371166404163 : Rat) / 549755813888), ((92791601041 : Rat) / 137438953472)⟩
theorem q11EdgeS002G029082P06LogPositive_exact : logPos q11EdgeS002G029082P06LogArgument q11EdgeS002G029082P06LogK = q11EdgeS002G029082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G029082P06LogArgument q11EdgeS002G029082P06LogK q11EdgeS002G029082P06LogDown q11EdgeS002G029082P06LogUp q11EdgeS002G029082P06LogY q11EdgeS002G029082P06LogH0 q11EdgeS002G029082P06LogP6 q11EdgeS002G029082P06LogPositive
    q11EdgeS002G029082P06LogDown_exact q11EdgeS002G029082P06LogUp_exact q11EdgeS002G029082P06LogY_exact q11EdgeS002G029082P06LogH0_exact q11EdgeS002G029082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P06LogDown = N3.frac (539949048489) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G029082P06LogUp = N3.frac (1079898096979) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G029082P06LogY = N3.frac (-9806765399) (1089704862377) := rfl
  have hBridge7 : q11EdgeS002G029082P06LogH0 = N3.frac (8180952133315807312930638682312112737195978081403683410147533679603683310657477661084046555613580927821522587294255409390892) (8180731268889542623460660153960803291714357981498926820479426657049484099852431477120586339440221560501385915022463323213785) := rfl
  have hBridge8 : q11EdgeS002G029082P06LogP6 = N3.frac (791242183752344419837533044381637986514080315508419694852673617490431129274708345215844460867241074489242883278291375201) (2803539408517579426478749667982571446004225728366455625997673057271921150483931074373689577513324334577753873715486718310884814163644087604122721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (539949048489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 539949048488 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G029082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1089704862377 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1089704862376 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-9806765399 : Int) * 1 < (0 : Int) * 1089704862377 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9806765398 rfl
  have hBridge16 : q11EdgeS002G029082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G029082P06LogY) = N3.frac (9806765399) (1089704862377) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-9806765399) (1089704862377))
  have hInt18 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8180731268889542623460660153960803291714357981498926820479426657049484099852431477120586339440221560501385915022463323213785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8914582641508499626112674204545424782449963048624199563083727810479973247908543568784511361253252842804550917647319612486207652774266945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-9806765399 : Int) * (8180952133315807312930638682312112737195978081403683410147533679603683310657477661084046555613580927821522587294255409390892 : Int) * (8914582641508499626112674204545424782449963048624199563083727810479973247908543568784511361253252842804550917647319612486207652774266945 : Int) = (-80228678311876694296199352716669380509720698130672047817785158774324553523909519867334476592496394657446424156574260980283179331345908 : Int) * 1089704862377 * 8180731268889542623460660153960803291714357981498926820479426657049484099852431477120586339440221560501385915022463323213785 := rfl
  have hBridge22 : (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogH0) = N3.frac (-80228678311876694296199352716669380509720698130672047817785158774324553523909519867334476592496394657446424156574260980283179331345908) (8914582641508499626112674204545424782449963048624199563083727810479973247908543568784511361253252842804550917647319612486207652774266945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8914582641508499626112674204545424782449963048624199563083727810479973247908543568784511361253252842804550917647319612486207652774266945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8914582641508499626112674204545424782449963048624199563083727810479973247908543568784511361253252842804550917647319612486207652774266945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-80228678311876694296199352716669380509720698130672047817785158774324553523909519867334476592496394657446424156574260980283179331345908 : Int) * (8914582641508499626112674204545424782449963048624199563083727810479973247908543568784511361253252842804550917647319612486207652774266945 : Int) = (-160457356623753388592398705433338761019441396261344095635570317548649107047819039734668953184992789314892848313148521960566358662691816 : Int) * 1 * 8914582641508499626112674204545424782449963048624199563083727810479973247908543568784511361253252842804550917647319612486207652774266945 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogH0)) = N3.frac (-160457356623753388592398705433338761019441396261344095635570317548649107047819039734668953184992789314892848313148521960566358662691816) (8914582641508499626112674204545424782449963048624199563083727810479973247908543568784511361253252842804550917647319612486207652774266945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2803539408517579426478749667982571446004225728366455625997673057271921150483931074373689577513324334577753873715486718310884814163644087604122721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3055030525327144870516192496663982460802604683890011112951071702196739676354487618350335152533876367894816387362913092030534102319293000839460281345123767817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9806765399 : Int) * (791242183752344419837533044381637986514080315508419694852673617490431129274708345215844460867241074489242883278291375201 : Int) * (3055030525327144870516192496663982460802604683890011112951071702196739676354487618350335152533876367894816387362913092030534102319293000839460281345123767817 : Int) = (7759526469851691241593448261160978757090311464434973356651338034645321212163705765679290645398669301892688705440543546161293470199 : Int) * 1089704862377 * 2803539408517579426478749667982571446004225728366455625997673057271921150483931074373689577513324334577753873715486718310884814163644087604122721 := rfl
  have hBridge32 : ((-q11EdgeS002G029082P06LogY) * q11EdgeS002G029082P06LogP6) = N3.frac (7759526469851691241593448261160978757090311464434973356651338034645321212163705765679290645398669301892688705440543546161293470199) (3055030525327144870516192496663982460802604683890011112951071702196739676354487618350335152533876367894816387362913092030534102319293000839460281345123767817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1089704862377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-9806765399 : Int) * (-9806765399 : Int) * (1187456687088076510090129 : Int) = (96172647591023629201 : Int) * 1089704862377 * 1089704862377 := rfl
  have hBridge37 : (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogY) = N3.frac (96172647591023629201) (1187456687088076510090129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G029082P06LogY ^ 2) = (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogY) := pow_two q11EdgeS002G029082P06LogY
  have hBridge39 : (q11EdgeS002G029082P06LogY ^ 2) = N3.frac (96172647591023629201) (1187456687088076510090129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1187456687088076510090129 - (96172647591023629201 : Int) * 1) * (1187456687088076510090129 : Int) = (1187360514440485486460928 : Int) * 1 * 1187456687088076510090129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G029082P06LogY ^ 2)) = N3.frac (1187360514440485486460928) (1187456687088076510090129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3055030525327144870516192496663982460802604683890011112951071702196739676354487618350335152533876367894816387362913092030534102319293000839460281345123767817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1187456687088076510090129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3054783097040044479905041455742535644863446997062645421166533686023022851903890654667901348281879095501079561148708983002524080225526610782581435653678956544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1187360514440485486460928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (7759526469851691241593448261160978757090311464434973356651338034645321212163705765679290645398669301892688705440543546161293470199 : Int) * 1187456687088076510090129 * (3054783097040044479905041455742535644863446997062645421166533686023022851903890654667901348281879095501079561148708983002524080225526610782581435653678956544 : Int) = (7759526469851691241593448261160978757090311464434973356651338034645321212163705765679290645398669301892688705440543546161293470199 : Int) * 3055030525327144870516192496663982460802604683890011112951071702196739676354487618350335152533876367894816387362913092030534102319293000839460281345123767817 * (1187360514440485486460928 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G029082P06LogY) * q11EdgeS002G029082P06LogP6) / ((1 : Rat) - (q11EdgeS002G029082P06LogY ^ 2))) = N3.frac (7759526469851691241593448261160978757090311464434973356651338034645321212163705765679290645398669301892688705440543546161293470199) (3054783097040044479905041455742535644863446997062645421166533686023022851903890654667901348281879095501079561148708983002524080225526610782581435653678956544) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3054783097040044479905041455742535644863446997062645421166533686023022851903890654667901348281879095501079561148708983002524080225526610782581435653678956544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1527391548520022239952520727871267822431723498531322710583266843011511425951945327333950674140939547750539780574354491501262040112763305391290717826839478272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (7759526469851691241593448261160978757090311464434973356651338034645321212163705765679290645398669301892688705440543546161293470199 : Int) * (1527391548520022239952520727871267822431723498531322710583266843011511425951945327333950674140939547750539780574354491501262040112763305391290717826839478272 : Int) = (7759526469851691241593448261160978757090311464434973356651338034645321212163705765679290645398669301892688705440543546161293470199 : Int) * 1 * 3054783097040044479905041455742535644863446997062645421166533686023022851903890654667901348281879095501079561148708983002524080225526610782581435653678956544 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G029082P06LogY) * q11EdgeS002G029082P06LogP6) / ((1 : Rat) - (q11EdgeS002G029082P06LogY ^ 2)))) = N3.frac (7759526469851691241593448261160978757090311464434973356651338034645321212163705765679290645398669301892688705440543546161293470199) (1527391548520022239952520727871267822431723498531322710583266843011511425951945327333950674140939547750539780574354491501262040112763305391290717826839478272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G029082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G029082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G029082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G029082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1079898096979 : Int) * 549755813888 - (539949048489 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G029082P06LogUp - q11EdgeS002G029082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079898096978 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (539949048489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1079898096978 : Int) = (1 : Int) * 1099511627776 * (539949048489 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G029082P06LogUp - q11EdgeS002G029082P06LogDown) / q11EdgeS002G029082P06LogDown) = N3.frac (1) (1079898096978) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8914582641508499626112674204545424782449963048624199563083727810479973247908543568784511361253252842804550917647319612486207652774266945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1527391548520022239952520727871267822431723498531322710583266843011511425951945327333950674140939547750539780574354491501262040112763305391290717826839478272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (588045746180208562381720480230438111636213546934559243574557734559431898991498951023571009544261725883957815521126479227985885443413872575646926363333199134720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-160457356623753388592398705433338761019441396261344095635570317548649107047819039734668953184992789314892848313148521960566358662691816 : Int) * 1527391548520022239952520727871267822431723498531322710583266843011511425951945327333950674140939547750539780574354491501262040112763305391290717826839478272 - (7759526469851691241593448261160978757090311464434973356651338034645321212163705765679290645398669301892688705440543546161293470199 : Int) * 8914582641508499626112674204545424782449963048624199563083727810479973247908543568784511361253252842804550917647319612486207652774266945) * (588045746180208562381720480230438111636213546934559243574557734559431898991498951023571009544261725883957815521126479227985885443413872575646926363333199134720 : Int) = (-10584484972585570270942274230106952314337756652700451160564696468821064100555999171144659029809281941185006908168154129260725507913305735185902450134640991351 : Int) * 8914582641508499626112674204545424782449963048624199563083727810479973247908543568784511361253252842804550917647319612486207652774266945 * 1527391548520022239952520727871267822431723498531322710583266843011511425951945327333950674140939547750539780574354491501262040112763305391290717826839478272 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082P06LogY) * q11EdgeS002G029082P06LogP6) / ((1 : Rat) - (q11EdgeS002G029082P06LogY ^ 2))))) = N3.frac (-10584484972585570270942274230106952314337756652700451160564696468821064100555999171144659029809281941185006908168154129260725507913305735185902450134640991351) (588045746180208562381720480230438111636213546934559243574557734559431898991498951023571009544261725883957815521126479227985885443413872575646926363333199134720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G029082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (588045746180208562381720480230438111636213546934559243574557734559431898991498951023571009544261725883957815521126479227985885443413872575646926363333199134720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (56080412500401359785244033835452853358861307805496143681960843521063985728406806089741803125787899578471929123032234118269527954427134759487812649091072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10584484972585570270942274230106952314337756652700451160564696468821064100555999171144659029809281941185006908168154129260725507913305735185902450134640991351 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 588045746180208562381720480230438111636213546934559243574557734559431898991498951023571009544261725883957815521126479227985885443413872575646926363333199134720) * (56080412500401359785244033835452853358861307805496143681960843521063985728406806089741803125787899578471929123032234118269527954427134759487812649091072000000000000000000000 : Int) = (37862564662217638383105172109059543199373946110190936636603540847979631316591071277650496497065850862192731134050759527158626516218037559873981319278550177642844280486990649 : Int) * 588045746180208562381720480230438111636213546934559243574557734559431898991498951023571009544261725883957815521126479227985885443413872575646926363333199134720 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082P06LogY) * q11EdgeS002G029082P06LogP6) / ((1 : Rat) - (q11EdgeS002G029082P06LogY ^ 2))))) + ((q11EdgeS002G029082P06LogK : Rat) * L2.lo)) = N3.frac (37862564662217638383105172109059543199373946110190936636603540847979631316591071277650496497065850862192731134050759527158626516218037559873981319278550177642844280486990649) (56080412500401359785244033835452853358861307805496143681960843521063985728406806089741803125787899578471929123032234118269527954427134759487812649091072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8914582641508499626112674204545424782449963048624199563083727810479973247908543568784511361253252842804550917647319612486207652774266945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1527391548520022239952520727871267822431723498531322710583266843011511425951945327333950674140939547750539780574354491501262040112763305391290717826839478272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (588045746180208562381720480230438111636213546934559243574557734559431898991498951023571009544261725883957815521126479227985885443413872575646926363333199134720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-160457356623753388592398705433338761019441396261344095635570317548649107047819039734668953184992789314892848313148521960566358662691816 : Int) * 1527391548520022239952520727871267822431723498531322710583266843011511425951945327333950674140939547750539780574354491501262040112763305391290717826839478272 + (7759526469851691241593448261160978757090311464434973356651338034645321212163705765679290645398669301892688705440543546161293470199 : Int) * 8914582641508499626112674204545424782449963048624199563083727810479973247908543568784511361253252842804550917647319612486207652774266945) * (588045746180208562381720480230438111636213546934559243574557734559431898991498951023571009544261725883957815521126479227985885443413872575646926363333199134720 : Int) = (-10584484972585570270942268255271570528535500625745290066611053509281236485626514549614372352911948575131567335114357172285363050543002545967371905938668938121 : Int) * 8914582641508499626112674204545424782449963048624199563083727810479973247908543568784511361253252842804550917647319612486207652774266945 * 1527391548520022239952520727871267822431723498531322710583266843011511425951945327333950674140939547750539780574354491501262040112763305391290717826839478272 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082P06LogY) * q11EdgeS002G029082P06LogP6) / ((1 : Rat) - (q11EdgeS002G029082P06LogY ^ 2))))) = N3.frac (-10584484972585570270942268255271570528535500625745290066611053509281236485626514549614372352911948575131567335114357172285363050543002545967371905938668938121) (588045746180208562381720480230438111636213546934559243574557734559431898991498951023571009544261725883957815521126479227985885443413872575646926363333199134720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (588045746180208562381720480230438111636213546934559243574557734559431898991498951023571009544261725883957815521126479227985885443413872575646926363333199134720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1079898096978 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (196015248726736187460573493410146037212071182311519747858185911519810632997166317007857003181420575294652605173708826409328628481137957525215642121111066378240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-10584484972585570270942268255271570528535500625745290066611053509281236485626514549614372352911948575131567335114357172285363050543002545967371905938668938121 : Int) * 1079898096978 + (1 : Int) * 588045746180208562381720480230438111636213546934559243574557734559431898991498951023571009544261725883957815521126479227985885443413872575646926363333199134720) * (196015248726736187460573493410146037212071182311519747858185911519810632997166317007857003181420575294652605173708826409328628481137957525215642121111066378240 : Int) = (-3528161657347010696404669339015585846366942690420931326854354038299092577374042705100034185657840741551479304138731442086175111080851965125216886220628522627 : Int) * 588045746180208562381720480230438111636213546934559243574557734559431898991498951023571009544261725883957815521126479227985885443413872575646926363333199134720 * 1079898096978 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082P06LogY) * q11EdgeS002G029082P06LogP6) / ((1 : Rat) - (q11EdgeS002G029082P06LogY ^ 2))))) + ((q11EdgeS002G029082P06LogUp - q11EdgeS002G029082P06LogDown) / q11EdgeS002G029082P06LogDown)) = N3.frac (-3528161657347010696404669339015585846366942690420931326854354038299092577374042705100034185657840741551479304138731442086175111080851965125216886220628522627) (196015248726736187460573493410146037212071182311519747858185911519810632997166317007857003181420575294652605173708826409328628481137957525215642121111066378240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G029082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (196015248726736187460573493410146037212071182311519747858185911519810632997166317007857003181420575294652605173708826409328628481137957525215642121111066378240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (18693470833467119928414677945150951119620435935165381227320281173687995242802268696580601041929299859490643041010744706089842651475711586495937549697024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3528161657347010696404669339015585846366942690420931326854354038299092577374042705100034185657840741551479304138731442086175111080851965125216886220628522627 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 196015248726736187460573493410146037212071182311519747858185911519810632997166317007857003181420575294652605173708826409328628481137957525215642121111066378240) * (18693470833467119928414677945150951119620435935165381227320281173687995242802268696580601041929299859490643041010744706089842651475711586495937549697024000000000000000000000 : Int) = (12620854887423189863660977727684421508658281905684910171453787243619576914668605179810220671364481449263896701224019169756094537381818321319021734725774752514072347288850157 : Int) * 196015248726736187460573493410146037212071182311519747858185911519810632997166317007857003181420575294652605173708826409328628481137957525215642121111066378240 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082P06LogY) * q11EdgeS002G029082P06LogP6) / ((1 : Rat) - (q11EdgeS002G029082P06LogY ^ 2))))) + ((q11EdgeS002G029082P06LogUp - q11EdgeS002G029082P06LogDown) / q11EdgeS002G029082P06LogDown)) + ((q11EdgeS002G029082P06LogK : Rat) * L2.hi)) = N3.frac (12620854887423189863660977727684421508658281905684910171453787243619576914668605179810220671364481449263896701224019169756094537381818321319021734725774752514072347288850157) (18693470833467119928414677945150951119620435935165381227320281173687995242802268696580601041929299859490643041010744706089842651475711586495937549697024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (56080412500401359785244033835452853358861307805496143681960843521063985728406806089741803125787899578471929123032234118269527954427134759487812649091072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (742332808326 : Int) * 56080412500401359785244033835452853358861307805496143681960843521063985728406806089741803125787899578471929123032234118269527954427134759487812649091072000000000000000000000 ≤ (37862564662217638383105172109059543199373946110190936636603540847979631316591071277650496497065850862192731134050759527158626516218037559873981319278550177642844280486990649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25514173057180590728411723797261890945483686280839024368121128490385697466985957698323163836044108175920346678390411207073450241109724619053626687512205596742602473680666624 rfl
  have hInt115 : (37862564662217638383105172109059543199373946110190936636603540847979631316591071277650496497065850862192731134050759527158626516218037559873981319278550177642844280486990649 : Int) * 1099511627776 < ((742332808326 : Int)+1) * 56080412500401359785244033835452853358861307805496143681960843521063985728406806089741803125787899578471929123032234118269527954427134759487812649091072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30566239443220769056832310038190962413377621524657119313839715030678288261420848391418639289743791402551582444641822911196077713317410140434185961578866403257397526319333375 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082P06LogY) * q11EdgeS002G029082P06LogP6) / ((1 : Rat) - (q11EdgeS002G029082P06LogY ^ 2))))) + ((q11EdgeS002G029082P06LogK : Rat) * L2.lo))) = N3.frac (742332808326) 1099511627776 := root129_rdn_cert (742332808326 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (18693470833467119928414677945150951119620435935165381227320281173687995242802268696580601041929299859490643041010744706089842651475711586495937549697024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((742332808328 : Int)-1) * 18693470833467119928414677945150951119620435935165381227320281173687995242802268696580601041929299859490643041010744706089842651475711586495937549697024000000000000000000000 < (12620854887423189863660977727684421508658281905684910171453787243619576914668605179810220671364481449263896701224019169756094537381818321319021734725774752514072347288850157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8844242487610047946804735658830097811796949109262560245068115271685578157081467568765106389727066538932498714230459053715870865955500296856909205152386914192816578423160831 rfl
  have hInt119 : (12620854887423189863660977727684421508658281905684910171453787243619576914668605179810220671364481449263896701224019169756094537381818321319021734725774752514072347288850157 : Int) * 1099511627776 ≤ (742332808328 : Int) * 18693470833467119928414677945150951119620435935165381227320281173687995242802268696580601041929299859490643041010744706089842651475711586495937549697024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9849228345857071981609942286320853307823486825902820982252165902002417085720801127815494652202233320558144326780285652373971785520211289639028344544637085807183421576839168 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082P06LogY) * q11EdgeS002G029082P06LogP6) / ((1 : Rat) - (q11EdgeS002G029082P06LogY ^ 2))))) + ((q11EdgeS002G029082P06LogUp - q11EdgeS002G029082P06LogDown) / q11EdgeS002G029082P06LogDown)) + ((q11EdgeS002G029082P06LogK : Rat) * L2.hi))) = N3.frac (742332808328) 1099511627776 := root129_rup_cert (742332808328 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G029082P06LogPositive.lo = N3.frac (371166404163) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G029082P06LogPositive.hi = N3.frac (92791601041) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (742332808326 : Int) * 549755813888 = (371166404163 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082P06LogY) * q11EdgeS002G029082P06LogP6) / ((1 : Rat) - (q11EdgeS002G029082P06LogY ^ 2))))) + ((q11EdgeS002G029082P06LogK : Rat) * L2.lo))) = q11EdgeS002G029082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (742332808328 : Int) * 137438953472 = (92791601041 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G029082P06LogY * q11EdgeS002G029082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082P06LogY) * q11EdgeS002G029082P06LogP6) / ((1 : Rat) - (q11EdgeS002G029082P06LogY ^ 2))))) + ((q11EdgeS002G029082P06LogUp - q11EdgeS002G029082P06LogDown) / q11EdgeS002G029082P06LogDown)) + ((q11EdgeS002G029082P06LogK : Rat) * L2.hi))) = q11EdgeS002G029082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G029082P06LogValue : QI := ⟨((371166404163 : Rat) / 549755813888), ((92791601041 : Rat) / 137438953472)⟩
theorem q11EdgeS002G029082P06LogValue_exact : logI q11EdgeS002G029082P06LogArgument = q11EdgeS002G029082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G029082P06LogArgument q11EdgeS002G029082P06LogK q11EdgeS002G029082P06LogPositive q11EdgeS002G029082P06LogValue q11EdgeS002G029082P06LogK_exact q11EdgeS002G029082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P06LogArgument = N3.frac (759988252865025898636073505940895737921) (386895728095051713413007314598025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (386895728095051713413007314598025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386895728095051713413007314598024999999 rfl
  have hInt7 : (0 : Int) * 386895728095051713413007314598025000000 < (759988252865025898636073505940895737921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 759988252865025898636073505940895737920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G029082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082P06LogPositive.lo = N3.frac (371166404163) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G029082P06LogPositive.hi = N3.frac (92791601041) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G029082P06LogValue.lo = N3.frac (371166404163) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G029082P06LogValue.hi = N3.frac (92791601041) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (371166404163 : Int) * 549755813888 = (371166404163 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G029082P06LogPositive.lo = q11EdgeS002G029082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (92791601041 : Int) * 137438953472 = (92791601041 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G029082P06LogPositive.hi = q11EdgeS002G029082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G029082P06AtanMagnitude : Rat := ((27309544865760496161 : Rat) / 3765237321875000000)
def q11EdgeS002G029082P06AtanReduced : Rat := ((3765237321875000000 : Rat) / 27309544865760496161)
def q11EdgeS002G029082P06AtanRatio : Rat := ((-12248595578260496161 : Rat) / 113003416784916984644)
def q11EdgeS002G029082P06AtanDown : Rat := ((-14897196967 : Rat) / 137438953472)
def q11EdgeS002G029082P06AtanUp : Rat := ((-119177575735 : Rat) / 1099511627776)
def q11EdgeS002G029082P06AtanIndex : Nat := 1
theorem q11EdgeS002G029082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G029082P06AtanArgument = q11EdgeS002G029082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G029082P06AtanArgument = N3.frac (27309544865760496161) (3765237321875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt5 : (0 : Int) * 3765237321875000000 ≤ (27309544865760496161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27309544865760496161 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G029082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G029082P06AtanMagnitude = N3.frac (27309544865760496161) (3765237321875000000) := rfl
  have hInt8 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (27309544865760496161 : Int) * 3765237321875000000 = (27309544865760496161 : Int) * 3765237321875000000 := rfl
  have hBridge11 : q11EdgeS002G029082P06AtanArgument = q11EdgeS002G029082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G029082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G029082P06AtanMagnitude = q11EdgeS002G029082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G029082P06AtanMagnitude = N3.frac (27309544865760496161) (3765237321875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt5 : (1 : Int) * 3765237321875000000 < (27309544865760496161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23544307543885496160 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G029082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27309544865760496161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (27309544865760496161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3765237321875000000 * (27309544865760496161 : Int) = (3765237321875000000 : Int) * 1 * (27309544865760496161 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G029082P06AtanMagnitude) = N3.frac (3765237321875000000) (27309544865760496161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G029082P06AtanReduced = N3.frac (3765237321875000000) (27309544865760496161) := rfl
  have hInt14 : (27309544865760496161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (27309544865760496161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3765237321875000000 : Int) * 27309544865760496161 = (3765237321875000000 : Int) * 27309544865760496161 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G029082P06AtanMagnitude) = q11EdgeS002G029082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G029082P06AtanIndex_exact : atIdx q11EdgeS002G029082P06AtanReduced = q11EdgeS002G029082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G029082P06AtanReduced = N3.frac (3765237321875000000) (27309544865760496161) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (27309544865760496161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27309544865760496160 rfl
  have hInt12 : (1 : Int) * 27309544865760496161 ≤ (3765237321875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2812353709239503839 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G029082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (27309544865760496161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27309544865760496160 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (3765237321875000000 : Int) * 8 < (3 : Int) * 27309544865760496161 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51806736022281488482 rfl
  have hBridge25 : q11EdgeS002G029082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G029082P06AtanIndex]
theorem q11EdgeS002G029082P06AtanRatio_exact : (q11EdgeS002G029082P06AtanReduced - (q11EdgeS002G029082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G029082P06AtanReduced * ((q11EdgeS002G029082P06AtanIndex : Rat) / 4)) = q11EdgeS002G029082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G029082P06AtanReduced = N3.frac (3765237321875000000) (27309544865760496161) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G029082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G029082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G029082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G029082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (27309544865760496161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109238179463041984644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3765237321875000000 : Int) * 4 - (1 : Int) * 27309544865760496161) * (109238179463041984644 : Int) = (-12248595578260496161 : Int) * 27309544865760496161 * 4 := rfl
  have hBridge16 : (q11EdgeS002G029082P06AtanReduced - ((q11EdgeS002G029082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-12248595578260496161) (109238179463041984644) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (27309544865760496161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27309544865760496161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3765237321875000000 : Int) * (1 : Int) * (27309544865760496161 : Int) = (941309330468750000 : Int) * 27309544865760496161 * 4 := rfl
  have hBridge22 : (q11EdgeS002G029082P06AtanReduced * ((q11EdgeS002G029082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (941309330468750000) (27309544865760496161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27309544865760496161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27309544865760496161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 27309544865760496161 + (941309330468750000 : Int) * 1) * (27309544865760496161 : Int) = (28250854196229246161 : Int) * 1 * 27309544865760496161 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G029082P06AtanReduced * ((q11EdgeS002G029082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (28250854196229246161) (27309544865760496161) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (109238179463041984644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (27309544865760496161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113003416784916984644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28250854196229246161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-12248595578260496161 : Int) * 27309544865760496161 * (113003416784916984644 : Int) = (-12248595578260496161 : Int) * 109238179463041984644 * (28250854196229246161 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G029082P06AtanReduced - ((q11EdgeS002G029082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082P06AtanReduced * ((q11EdgeS002G029082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-12248595578260496161) (113003416784916984644) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G029082P06AtanRatio = N3.frac (-12248595578260496161) (113003416784916984644) := rfl
  have hInt35 : (113003416784916984644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (113003416784916984644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-12248595578260496161 : Int) * 113003416784916984644 = (-12248595578260496161 : Int) * 113003416784916984644 := rfl
  have hBridge38 : ((q11EdgeS002G029082P06AtanReduced - ((q11EdgeS002G029082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082P06AtanReduced * ((q11EdgeS002G029082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G029082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G029082P06AtanDown_exact : rdn q11EdgeS002G029082P06AtanRatio = q11EdgeS002G029082P06AtanDown := by
  have hBridge1 : q11EdgeS002G029082P06AtanRatio = N3.frac (-12248595578260496161) (113003416784916984644) := rfl
  have hInt2 : 0 < (113003416784916984644 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-119177575736 : Int) * 113003416784916984644 ≤ (-12248595578260496161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88103427344550030048 rfl
  have hInt4 : (-12248595578260496161 : Int) * 1099511627776 < ((-119177575736 : Int)+1) * 113003416784916984644 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24899989440366954595 rfl
  have hBridge5 : (rdn q11EdgeS002G029082P06AtanRatio) = N3.frac (-119177575736) 1099511627776 := root129_rdn_cert (-119177575736 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082P06AtanDown = N3.frac (-14897196967) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-119177575736 : Int) * 137438953472 = (-14897196967 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G029082P06AtanRatio) = q11EdgeS002G029082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G029082P06AtanUp_exact : rup q11EdgeS002G029082P06AtanRatio = q11EdgeS002G029082P06AtanUp := by
  have hBridge1 : q11EdgeS002G029082P06AtanRatio = N3.frac (-12248595578260496161) (113003416784916984644) := rfl
  have hInt2 : 0 < (113003416784916984644 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-119177575735 : Int)-1) * 113003416784916984644 < (-12248595578260496161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88103427344550030047 rfl
  have hInt4 : (-12248595578260496161 : Int) * 1099511627776 ≤ (-119177575735 : Int) * 113003416784916984644 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24899989440366954596 rfl
  have hBridge5 : (rup q11EdgeS002G029082P06AtanRatio) = N3.frac (-119177575735) 1099511627776 := root129_rup_cert (-119177575735 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082P06AtanUp = N3.frac (-119177575735) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-119177575735 : Int) * 1099511627776 = (-119177575735 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G029082P06AtanRatio) = q11EdgeS002G029082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G029082P06AtanH0 : Rat := ((8300599017956904104169380390537723285118231206119478875768419700643034013917122783721487182862825048660239260916277 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS002G029082P06AtanH1 : Rat := ((146020578106800353362396789957220645219426017446510085268899381841763362329793439100559796347 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS002G029082P06AtanH2 : Rat := ((4631968418314001096963997533290398391850856254916471015228280851990997 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS002G029082P06AtanH3 : Rat := ((35004693637305100129336845283595056501269797215 : Rat) / (693 * 2 ^ 148))
def q11EdgeS002G029082P06AtanH4 : Rat := ((205786786949002043410823 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G029082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082P06AtanP1 : Rat := ((221926477473593999089 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G029082P06AtanP2 : Rat := ((49251361403837624716617234879111732829921 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G029082P06AtanP3 : Rat := ((10930181147132607541228072095348334374809348741299817465941969 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G029082P06AtanP4 : Rat := ((2425696600131426443686103404465226041485061703862178983295397716254400155112866241 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G029082P06AtanP5 : Rat := ((538326301886840561064728994862020649931699652489006064092203046678540194422131009790127190232332854449 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G029082P06AtanP6 : Rat := ((119468859909133084503179782447456856403308087863461950168718779818233262151678175148180033042154588491305921741264475596961 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G029082P06AtanH6_exact : hsum (-q11EdgeS002G029082P06AtanDown ^ 2) 6 0 = q11EdgeS002G029082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G029082P06AtanDown = N3.frac (-14897196967) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14897196967 : Int) * (-14897196967 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (221926477473593999089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanDown) = N3.frac (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P06AtanDown ^ 2) = (q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanDown) := pow_two q11EdgeS002G029082P06AtanDown
  have hBridge8 : (q11EdgeS002G029082P06AtanDown ^ 2) = N3.frac (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P06AtanDown ^ 2)) = N3.frac (-221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G029082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G029082P06AtanH5_exact : hsum (-q11EdgeS002G029082P06AtanDown ^ 2) 5 1 = q11EdgeS002G029082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G029082P06AtanDown = N3.frac (-14897196967) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14897196967 : Int) * (-14897196967 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (221926477473593999089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanDown) = N3.frac (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P06AtanDown ^ 2) = (q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanDown) := pow_two q11EdgeS002G029082P06AtanDown
  have hBridge8 : (q11EdgeS002G029082P06AtanDown ^ 2) = N3.frac (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P06AtanDown ^ 2)) = N3.frac (-221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-221926477473593999089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P06AtanDown ^ 2)) * q11EdgeS002G029082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082P06AtanDown ^ 2)) * q11EdgeS002G029082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082P06AtanDown ^ 2)) * q11EdgeS002G029082P06AtanH6)) = q11EdgeS002G029082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P06AtanDown ^ 2) 5 0 q11EdgeS002G029082P06AtanH6 q11EdgeS002G029082P06AtanH5 q11EdgeS002G029082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b43a04933cd8bf1c : q11EdgeS002G029082P06AtanH4 = N3.frac (205786786949002043410823) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G029082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P06AtanH4_exact : hsum (-q11EdgeS002G029082P06AtanDown ^ 2) 4 2 = q11EdgeS002G029082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G029082P06AtanDown = N3.frac (-14897196967) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14897196967 : Int) * (-14897196967 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (221926477473593999089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanDown) = N3.frac (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P06AtanDown ^ 2) = (q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanDown) := pow_two q11EdgeS002G029082P06AtanDown
  have hBridge8 : (q11EdgeS002G029082P06AtanDown ^ 2) = N3.frac (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P06AtanDown ^ 2)) = N3.frac (-221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P06AtanH4 = N3.frac (205786786949002043410823) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b43a04933cd8bf1c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-221926477473593999089 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-221926477473593999089 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P06AtanDown ^ 2)) * q11EdgeS002G029082P06AtanH5) = N3.frac (-221926477473593999089) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-221926477473593999089 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (205786786949002043410823 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082P06AtanDown ^ 2)) * q11EdgeS002G029082P06AtanH5)) = N3.frac (205786786949002043410823) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (205786786949002043410823 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (205786786949002043410823 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082P06AtanDown ^ 2)) * q11EdgeS002G029082P06AtanH5)) = q11EdgeS002G029082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P06AtanDown ^ 2) 4 1 q11EdgeS002G029082P06AtanH5 q11EdgeS002G029082P06AtanH4 q11EdgeS002G029082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cedc9e0321d0cd28 : q11EdgeS002G029082P06AtanH3 = N3.frac (35004693637305100129336845283595056501269797215) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G029082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P06AtanH3_exact : hsum (-q11EdgeS002G029082P06AtanDown ^ 2) 3 3 = q11EdgeS002G029082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G029082P06AtanDown = N3.frac (-14897196967) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14897196967 : Int) * (-14897196967 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (221926477473593999089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanDown) = N3.frac (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P06AtanDown ^ 2) = (q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanDown) := pow_two q11EdgeS002G029082P06AtanDown
  have hBridge8 : (q11EdgeS002G029082P06AtanDown ^ 2) = N3.frac (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P06AtanDown ^ 2)) = N3.frac (-221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P06AtanH3 = N3.frac (35004693637305100129336845283595056501269797215) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_cedc9e0321d0cd28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P06AtanH4 = N3.frac (205786786949002043410823) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b43a04933cd8bf1c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-221926477473593999089 : Int) * (205786786949002043410823 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-45669536738200989550818922897135446314740247 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P06AtanDown ^ 2)) * q11EdgeS002G029082P06AtanH4) = N3.frac (-45669536738200989550818922897135446314740247) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-45669536738200989550818922897135446314740247 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35004693637305100129336845283595056501269797215 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082P06AtanDown ^ 2)) * q11EdgeS002G029082P06AtanH4)) = N3.frac (35004693637305100129336845283595056501269797215) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35004693637305100129336845283595056501269797215 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35004693637305100129336845283595056501269797215 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082P06AtanDown ^ 2)) * q11EdgeS002G029082P06AtanH4)) = q11EdgeS002G029082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P06AtanDown ^ 2) 3 2 q11EdgeS002G029082P06AtanH4 q11EdgeS002G029082P06AtanH3 q11EdgeS002G029082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9b035dc0fd6484f9 : q11EdgeS002G029082P06AtanH2 = N3.frac (4631968418314001096963997533290398391850856254916471015228280851990997) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G029082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P06AtanH2_exact : hsum (-q11EdgeS002G029082P06AtanDown ^ 2) 2 4 = q11EdgeS002G029082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G029082P06AtanDown = N3.frac (-14897196967) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14897196967 : Int) * (-14897196967 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (221926477473593999089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanDown) = N3.frac (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P06AtanDown ^ 2) = (q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanDown) := pow_two q11EdgeS002G029082P06AtanDown
  have hBridge8 : (q11EdgeS002G029082P06AtanDown ^ 2) = N3.frac (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P06AtanDown ^ 2)) = N3.frac (-221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P06AtanH2 = N3.frac (4631968418314001096963997533290398391850856254916471015228280851990997) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_9b035dc0fd6484f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P06AtanH3 = N3.frac (35004693637305100129336845283595056501269797215) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_cedc9e0321d0cd28
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-221926477473593999089 : Int) * (35004693637305100129336845283595056501269797215 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-7768468353969449492412566107150524471355803257736633424583924737135 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P06AtanDown ^ 2)) * q11EdgeS002G029082P06AtanH3) = N3.frac (-7768468353969449492412566107150524471355803257736633424583924737135) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-7768468353969449492412566107150524471355803257736633424583924737135 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4631968418314001096963997533290398391850856254916471015228280851990997 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082P06AtanDown ^ 2)) * q11EdgeS002G029082P06AtanH3)) = N3.frac (4631968418314001096963997533290398391850856254916471015228280851990997) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4631968418314001096963997533290398391850856254916471015228280851990997 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4631968418314001096963997533290398391850856254916471015228280851990997 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082P06AtanDown ^ 2)) * q11EdgeS002G029082P06AtanH3)) = q11EdgeS002G029082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P06AtanDown ^ 2) 2 3 q11EdgeS002G029082P06AtanH3 q11EdgeS002G029082P06AtanH2 q11EdgeS002G029082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3fb062fcaeb3fcbf : q11EdgeS002G029082P06AtanH1 = N3.frac (146020578106800353362396789957220645219426017446510085268899381841763362329793439100559796347) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G029082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P06AtanH1_exact : hsum (-q11EdgeS002G029082P06AtanDown ^ 2) 1 5 = q11EdgeS002G029082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G029082P06AtanDown = N3.frac (-14897196967) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14897196967 : Int) * (-14897196967 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (221926477473593999089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanDown) = N3.frac (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P06AtanDown ^ 2) = (q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanDown) := pow_two q11EdgeS002G029082P06AtanDown
  have hBridge8 : (q11EdgeS002G029082P06AtanDown ^ 2) = N3.frac (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P06AtanDown ^ 2)) = N3.frac (-221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P06AtanH1 = N3.frac (146020578106800353362396789957220645219426017446510085268899381841763362329793439100559796347) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3fb062fcaeb3fcbf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P06AtanH2 = N3.frac (4631968418314001096963997533290398391850856254916471015228280851990997) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_9b035dc0fd6484f9
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-221926477473593999089 : Int) * (4631968418314001096963997533290398391850856254916471015228280851990997 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-1027956434845360990106633174831340781476857221249687823897006846006037746872429377054201733 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P06AtanDown ^ 2)) * q11EdgeS002G029082P06AtanH2) = N3.frac (-1027956434845360990106633174831340781476857221249687823897006846006037746872429377054201733) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-1027956434845360990106633174831340781476857221249687823897006846006037746872429377054201733 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146020578106800353362396789957220645219426017446510085268899381841763362329793439100559796347 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082P06AtanDown ^ 2)) * q11EdgeS002G029082P06AtanH2)) = N3.frac (146020578106800353362396789957220645219426017446510085268899381841763362329793439100559796347) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146020578106800353362396789957220645219426017446510085268899381841763362329793439100559796347 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146020578106800353362396789957220645219426017446510085268899381841763362329793439100559796347 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082P06AtanDown ^ 2)) * q11EdgeS002G029082P06AtanH2)) = q11EdgeS002G029082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P06AtanDown ^ 2) 1 4 q11EdgeS002G029082P06AtanH2 q11EdgeS002G029082P06AtanH1 q11EdgeS002G029082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_aba26eaec507f08f : q11EdgeS002G029082P06AtanH0 = N3.frac (8300599017956904104169380390537723285118231206119478875768419700643034013917122783721487182862825048660239260916277) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G029082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P06AtanH0_exact : hsum (-q11EdgeS002G029082P06AtanDown ^ 2) 0 6 = q11EdgeS002G029082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G029082P06AtanDown = N3.frac (-14897196967) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14897196967 : Int) * (-14897196967 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (221926477473593999089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanDown) = N3.frac (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P06AtanDown ^ 2) = (q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanDown) := pow_two q11EdgeS002G029082P06AtanDown
  have hBridge8 : (q11EdgeS002G029082P06AtanDown ^ 2) = N3.frac (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P06AtanDown ^ 2)) = N3.frac (-221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P06AtanH0 = N3.frac (8300599017956904104169380390537723285118231206119478875768419700643034013917122783721487182862825048660239260916277) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_aba26eaec507f08f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P06AtanH1 = N3.frac (146020578106800353362396789957220645219426017446510085268899381841763362329793439100559796347) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3fb062fcaeb3fcbf
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-221926477473593999089 : Int) * (146020578106800353362396789957220645219426017446510085268899381841763362329793439100559796347 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-32405832537900001698959083766330781935070586615065356680361832908688760633526311038671055246075872689551143527883 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P06AtanDown ^ 2)) * q11EdgeS002G029082P06AtanH1) = N3.frac (-32405832537900001698959083766330781935070586615065356680361832908688760633526311038671055246075872689551143527883) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-32405832537900001698959083766330781935070586615065356680361832908688760633526311038671055246075872689551143527883 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8300599017956904104169380390537723285118231206119478875768419700643034013917122783721487182862825048660239260916277 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082P06AtanDown ^ 2)) * q11EdgeS002G029082P06AtanH1)) = N3.frac (8300599017956904104169380390537723285118231206119478875768419700643034013917122783721487182862825048660239260916277) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8300599017956904104169380390537723285118231206119478875768419700643034013917122783721487182862825048660239260916277 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8300599017956904104169380390537723285118231206119478875768419700643034013917122783721487182862825048660239260916277 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082P06AtanDown ^ 2)) * q11EdgeS002G029082P06AtanH1)) = q11EdgeS002G029082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P06AtanDown ^ 2) 0 5 q11EdgeS002G029082P06AtanH1 q11EdgeS002G029082P06AtanH0 q11EdgeS002G029082P06AtanH1_exact hBridge33
theorem q11EdgeS002G029082P06AtanP0_exact : (q11EdgeS002G029082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G029082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G029082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a1461813d4c3bffc : q11EdgeS002G029082P06AtanP1 = N3.frac (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G029082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P06AtanP1_exact : (q11EdgeS002G029082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G029082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G029082P06AtanP1 = N3.frac (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a1461813d4c3bffc
  have hBridge2 : q11EdgeS002G029082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082P06AtanDown = N3.frac (-14897196967) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14897196967 : Int) * (-14897196967 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (221926477473593999089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanDown) = N3.frac (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P06AtanDown ^ 2) = (q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanDown) := pow_two q11EdgeS002G029082P06AtanDown
  have hBridge10 : (q11EdgeS002G029082P06AtanDown ^ 2) = N3.frac (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (221926477473593999089 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (221926477473593999089 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P06AtanP0 * (q11EdgeS002G029082P06AtanDown ^ 2)) = N3.frac (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (221926477473593999089 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (221926477473593999089 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P06AtanP0 * (q11EdgeS002G029082P06AtanDown ^ 2)) = q11EdgeS002G029082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P06AtanDown ^ 2) 0 q11EdgeS002G029082P06AtanP0 q11EdgeS002G029082P06AtanP1 q11EdgeS002G029082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0a583b332088e5b4 : q11EdgeS002G029082P06AtanP2 = N3.frac (49251361403837624716617234879111732829921) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G029082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P06AtanP2_exact : (q11EdgeS002G029082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G029082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G029082P06AtanP2 = N3.frac (49251361403837624716617234879111732829921) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0a583b332088e5b4
  have hBridge2 : q11EdgeS002G029082P06AtanP1 = N3.frac (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a1461813d4c3bffc
  have hBridge3 : q11EdgeS002G029082P06AtanDown = N3.frac (-14897196967) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14897196967 : Int) * (-14897196967 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (221926477473593999089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanDown) = N3.frac (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P06AtanDown ^ 2) = (q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanDown) := pow_two q11EdgeS002G029082P06AtanDown
  have hBridge10 : (q11EdgeS002G029082P06AtanDown ^ 2) = N3.frac (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (221926477473593999089 : Int) * (221926477473593999089 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (49251361403837624716617234879111732829921 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P06AtanP1 * (q11EdgeS002G029082P06AtanDown ^ 2)) = N3.frac (49251361403837624716617234879111732829921) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49251361403837624716617234879111732829921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (49251361403837624716617234879111732829921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P06AtanP1 * (q11EdgeS002G029082P06AtanDown ^ 2)) = q11EdgeS002G029082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P06AtanDown ^ 2) 1 q11EdgeS002G029082P06AtanP1 q11EdgeS002G029082P06AtanP2 q11EdgeS002G029082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_32c64440b83d57ce : q11EdgeS002G029082P06AtanP3 = N3.frac (10930181147132607541228072095348334374809348741299817465941969) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G029082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P06AtanP3_exact : (q11EdgeS002G029082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G029082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G029082P06AtanP3 = N3.frac (10930181147132607541228072095348334374809348741299817465941969) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_32c64440b83d57ce
  have hBridge2 : q11EdgeS002G029082P06AtanP2 = N3.frac (49251361403837624716617234879111732829921) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0a583b332088e5b4
  have hBridge3 : q11EdgeS002G029082P06AtanDown = N3.frac (-14897196967) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14897196967 : Int) * (-14897196967 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (221926477473593999089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanDown) = N3.frac (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P06AtanDown ^ 2) = (q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanDown) := pow_two q11EdgeS002G029082P06AtanDown
  have hBridge10 : (q11EdgeS002G029082P06AtanDown ^ 2) = N3.frac (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49251361403837624716617234879111732829921 : Int) * (221926477473593999089 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (10930181147132607541228072095348334374809348741299817465941969 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P06AtanP2 * (q11EdgeS002G029082P06AtanDown ^ 2)) = N3.frac (10930181147132607541228072095348334374809348741299817465941969) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10930181147132607541228072095348334374809348741299817465941969 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (10930181147132607541228072095348334374809348741299817465941969 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P06AtanP2 * (q11EdgeS002G029082P06AtanDown ^ 2)) = q11EdgeS002G029082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P06AtanDown ^ 2) 2 q11EdgeS002G029082P06AtanP2 q11EdgeS002G029082P06AtanP3 q11EdgeS002G029082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_69808b0f29bb29b3 : q11EdgeS002G029082P06AtanP4 = N3.frac (2425696600131426443686103404465226041485061703862178983295397716254400155112866241) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G029082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P06AtanP4_exact : (q11EdgeS002G029082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G029082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G029082P06AtanP4 = N3.frac (2425696600131426443686103404465226041485061703862178983295397716254400155112866241) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_69808b0f29bb29b3
  have hBridge2 : q11EdgeS002G029082P06AtanP3 = N3.frac (10930181147132607541228072095348334374809348741299817465941969) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_32c64440b83d57ce
  have hBridge3 : q11EdgeS002G029082P06AtanDown = N3.frac (-14897196967) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14897196967 : Int) * (-14897196967 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (221926477473593999089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanDown) = N3.frac (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P06AtanDown ^ 2) = (q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanDown) := pow_two q11EdgeS002G029082P06AtanDown
  have hBridge10 : (q11EdgeS002G029082P06AtanDown ^ 2) = N3.frac (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10930181147132607541228072095348334374809348741299817465941969 : Int) * (221926477473593999089 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (2425696600131426443686103404465226041485061703862178983295397716254400155112866241 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P06AtanP3 * (q11EdgeS002G029082P06AtanDown ^ 2)) = N3.frac (2425696600131426443686103404465226041485061703862178983295397716254400155112866241) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2425696600131426443686103404465226041485061703862178983295397716254400155112866241 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (2425696600131426443686103404465226041485061703862178983295397716254400155112866241 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P06AtanP3 * (q11EdgeS002G029082P06AtanDown ^ 2)) = q11EdgeS002G029082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P06AtanDown ^ 2) 3 q11EdgeS002G029082P06AtanP3 q11EdgeS002G029082P06AtanP4 q11EdgeS002G029082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d7bc8417078fb06f : q11EdgeS002G029082P06AtanP5 = N3.frac (538326301886840561064728994862020649931699652489006064092203046678540194422131009790127190232332854449) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G029082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P06AtanP5_exact : (q11EdgeS002G029082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G029082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G029082P06AtanP5 = N3.frac (538326301886840561064728994862020649931699652489006064092203046678540194422131009790127190232332854449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d7bc8417078fb06f
  have hBridge2 : q11EdgeS002G029082P06AtanP4 = N3.frac (2425696600131426443686103404465226041485061703862178983295397716254400155112866241) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_69808b0f29bb29b3
  have hBridge3 : q11EdgeS002G029082P06AtanDown = N3.frac (-14897196967) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14897196967 : Int) * (-14897196967 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (221926477473593999089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanDown) = N3.frac (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P06AtanDown ^ 2) = (q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanDown) := pow_two q11EdgeS002G029082P06AtanDown
  have hBridge10 : (q11EdgeS002G029082P06AtanDown ^ 2) = N3.frac (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2425696600131426443686103404465226041485061703862178983295397716254400155112866241 : Int) * (221926477473593999089 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (538326301886840561064728994862020649931699652489006064092203046678540194422131009790127190232332854449 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P06AtanP4 * (q11EdgeS002G029082P06AtanDown ^ 2)) = N3.frac (538326301886840561064728994862020649931699652489006064092203046678540194422131009790127190232332854449) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (538326301886840561064728994862020649931699652489006064092203046678540194422131009790127190232332854449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (538326301886840561064728994862020649931699652489006064092203046678540194422131009790127190232332854449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P06AtanP4 * (q11EdgeS002G029082P06AtanDown ^ 2)) = q11EdgeS002G029082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P06AtanDown ^ 2) 4 q11EdgeS002G029082P06AtanP4 q11EdgeS002G029082P06AtanP5 q11EdgeS002G029082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f16078d2f84c3214 : q11EdgeS002G029082P06AtanP6 = N3.frac (119468859909133084503179782447456856403308087863461950168718779818233262151678175148180033042154588491305921741264475596961) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G029082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P06AtanP6_exact : (q11EdgeS002G029082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G029082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G029082P06AtanP6 = N3.frac (119468859909133084503179782447456856403308087863461950168718779818233262151678175148180033042154588491305921741264475596961) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_f16078d2f84c3214
  have hBridge2 : q11EdgeS002G029082P06AtanP5 = N3.frac (538326301886840561064728994862020649931699652489006064092203046678540194422131009790127190232332854449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d7bc8417078fb06f
  have hBridge3 : q11EdgeS002G029082P06AtanDown = N3.frac (-14897196967) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14897196967 : Int) * (-14897196967 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (221926477473593999089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanDown) = N3.frac (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P06AtanDown ^ 2) = (q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanDown) := pow_two q11EdgeS002G029082P06AtanDown
  have hBridge10 : (q11EdgeS002G029082P06AtanDown ^ 2) = N3.frac (221926477473593999089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (538326301886840561064728994862020649931699652489006064092203046678540194422131009790127190232332854449 : Int) * (221926477473593999089 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (119468859909133084503179782447456856403308087863461950168718779818233262151678175148180033042154588491305921741264475596961 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P06AtanP5 * (q11EdgeS002G029082P06AtanDown ^ 2)) = N3.frac (119468859909133084503179782447456856403308087863461950168718779818233262151678175148180033042154588491305921741264475596961) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119468859909133084503179782447456856403308087863461950168718779818233262151678175148180033042154588491305921741264475596961 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (119468859909133084503179782447456856403308087863461950168718779818233262151678175148180033042154588491305921741264475596961 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P06AtanP5 * (q11EdgeS002G029082P06AtanDown ^ 2)) = q11EdgeS002G029082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P06AtanDown ^ 2) 5 q11EdgeS002G029082P06AtanP5 q11EdgeS002G029082P06AtanP6 q11EdgeS002G029082P06AtanP5_exact hBridge19
def q11EdgeS002G029082P06AtanSeries : QI := ⟨((-30365261533703018337388406640159349472099134889239189997615940184859594816498703337292576739316486963025899079348450428274296071351091881996954824383 : Rat) / (45045 * 2 ^ 481)), ((-30365261533434899893756421421398467411057759087898121474385705379358294443114370405291407158126595050536902590654069936013285501001221167392842125633 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS002G029082P06AtanShifted : QI := ⟨((3674710064868652202440818756178642806661735643774923773651280044705426182427857152162277999600573097100945165155806974679968406373899421870394012778908036068975473 : Rat) / (4295825958251953125 * 2 ^ 481)), ((3674710064894221969839124827703913034217173875262693971347967477838234379005514454349860879724706901605556489689685346455079431878901039294158672184415520814619791 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS002G029082P06AtanPositive : QI := ⟨((38455581954498754629304185018164218448002427607552223423892263805899536255946482549402116924952241663799692803996258310164539155731214489596703973998334190889116529 : Rat) / (4295825958251953125 * 2 ^ 481)), ((38455581954524324396836595974265317103885983254674180534356786477809832803860095209376188214095022035037015146532165143244214088966665555919094440273800115282074767 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS002G029082P06AtanValue : QI := ⟨((12316141009 : Rat) / 8589934592), ((788233024577 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9f8aa6389d918131 : q11EdgeS002G029082P06AtanSeries.lo = N3.frac (-30365261533703018337388406640159349472099134889239189997615940184859594816498703337292576739316486963025899079348450428274296071351091881996954824383) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G029082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fcb69a213fd5d830 : q11EdgeS002G029082P06AtanSeries.hi = N3.frac (-30365261533434899893756421421398467411057759087898121474385705379358294443114370405291407158126595050536902590654069936013285501001221167392842125633) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G029082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P06AtanSeries_exact : atser q11EdgeS002G029082P06AtanRatio = q11EdgeS002G029082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G029082P06AtanRatio q11EdgeS002G029082P06AtanDown q11EdgeS002G029082P06AtanUp q11EdgeS002G029082P06AtanH0 q11EdgeS002G029082P06AtanP6 q11EdgeS002G029082P06AtanSeries
    q11EdgeS002G029082P06AtanDown_exact q11EdgeS002G029082P06AtanUp_exact q11EdgeS002G029082P06AtanH0_exact q11EdgeS002G029082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P06AtanDown = N3.frac (-14897196967) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G029082P06AtanUp = N3.frac (-119177575735) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G029082P06AtanH0 = N3.frac (8300599017956904104169380390537723285118231206119478875768419700643034013917122783721487182862825048660239260916277) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_aba26eaec507f08f
  have hBridge7 : q11EdgeS002G029082P06AtanP6 = N3.frac (119468859909133084503179782447456856403308087863461950168718779818233262151678175148180033042154588491305921741264475596961) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_f16078d2f84c3214
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-14897196967 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14897196966 rfl
  have hBridge11 : q11EdgeS002G029082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-14897196967 : Int) * (8300599017956904104169380390537723285118231206119478875768419700643034013917122783721487182862825048660239260916277 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (-123655658514590770357341945608187846822148590160207852547717871758802454261803997323022335833273451691952943731216283365331859 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanH0) = N3.frac (-123655658514590770357341945608187846822148590160207852547717871758802454261803997323022335833273451691952943731216283365331859) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G029082P06AtanDown) = N3.frac (14897196967) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-14897196967) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (14897196967 : Int) * (119468859909133084503179782447456856403308087863461950168718779818233262151678175148180033042154588491305921741264475596961 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (1779751137489285282060124556931974118074715775286134874173342544984125364224496004777562363805545118817815683233104504607892923617287 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G029082P06AtanDown) * q11EdgeS002G029082P06AtanP6) = N3.frac (1779751137489285282060124556931974118074715775286134874173342544984125364224496004777562363805545118817815683233104504607892923617287) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1779751137489285282060124556931974118074715775286134874173342544984125364224496004777562363805545118817815683233104504607892923617287 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (1779751137489285282060124556931974118074715775286134874173342544984125364224496004777562363805545118817815683233104504607892923617287 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G029082P06AtanDown) * q11EdgeS002G029082P06AtanP6) / (13 : Rat)) = N3.frac (1779751137489285282060124556931974118074715775286134874173342544984125364224496004777562363805545118817815683233104504607892923617287) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-123655658514590770357341945608187846822148590160207852547717871758802454261803997323022335833273451691952943731216283365331859 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (1779751137489285282060124556931974118074715775286134874173342544984125364224496004777562363805545118817815683233104504607892923617287 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-30365261533703018337388406640159349472099134889239189997615940184859594816498703337292576739316486963025899079348450428274296071351091881996954824383 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanH0) - (((-q11EdgeS002G029082P06AtanDown) * q11EdgeS002G029082P06AtanP6) / (13 : Rat))) = N3.frac (-30365261533703018337388406640159349472099134889239189997615940184859594816498703337292576739316486963025899079348450428274296071351091881996954824383) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-123655658514590770357341945608187846822148590160207852547717871758802454261803997323022335833273451691952943731216283365331859 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (1779751137489285282060124556931974118074715775286134874173342544984125364224496004777562363805545118817815683233104504607892923617287 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-30365261533690684662005605893154672808919596308600932217293207270181573552661963348518500982003378455844726651675042965589490657134159184036287025473 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanH0) + (((-q11EdgeS002G029082P06AtanDown) * q11EdgeS002G029082P06AtanP6) / (13 : Rat))) = N3.frac (-30365261533690684662005605893154672808919596308600932217293207270181573552661963348518500982003378455844726651675042965589490657134159184036287025473) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-119177575735 : Int) * 137438953472 - (-14897196967 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS002G029082P06AtanUp - q11EdgeS002G029082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-30365261533690684662005605893154672808919596308600932217293207270181573552661963348518500982003378455844726651675042965589490657134159184036287025473 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-30365261533434899893756421421398467411057759087898121474385705379358294443114370405291407158126595050536902590654069936013285501001221167392842125633 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanH0) + (((-q11EdgeS002G029082P06AtanDown) * q11EdgeS002G029082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G029082P06AtanUp - q11EdgeS002G029082P06AtanDown)) = N3.frac (-30365261533434899893756421421398467411057759087898121474385705379358294443114370405291407158126595050536902590654069936013285501001221167392842125633) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G029082P06AtanSeries.lo = N3.frac (-30365261533703018337388406640159349472099134889239189997615940184859594816498703337292576739316486963025899079348450428274296071351091881996954824383) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9f8aa6389d918131
  have hBridge53 : q11EdgeS002G029082P06AtanSeries.hi = N3.frac (-30365261533434899893756421421398467411057759087898121474385705379358294443114370405291407158126595050536902590654069936013285501001221167392842125633) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fcb69a213fd5d830
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-30365261533703018337388406640159349472099134889239189997615940184859594816498703337292576739316486963025899079348450428274296071351091881996954824383 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-30365261533703018337388406640159349472099134889239189997615940184859594816498703337292576739316486963025899079348450428274296071351091881996954824383 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanH0) - (((-q11EdgeS002G029082P06AtanDown) * q11EdgeS002G029082P06AtanP6) / (13 : Rat))) = q11EdgeS002G029082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-30365261533434899893756421421398467411057759087898121474385705379358294443114370405291407158126595050536902590654069936013285501001221167392842125633 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-30365261533434899893756421421398467411057759087898121474385705379358294443114370405291407158126595050536902590654069936013285501001221167392842125633 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G029082P06AtanDown * q11EdgeS002G029082P06AtanH0) + (((-q11EdgeS002G029082P06AtanDown) * q11EdgeS002G029082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G029082P06AtanUp - q11EdgeS002G029082P06AtanDown)) = q11EdgeS002G029082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8587d2e44eccc1ae : q11EdgeS002G029082P06AtanShifted.lo = N3.frac (3674710064868652202440818756178642806661735643774923773651280044705426182427857152162277999600573097100945165155806974679968406373899421870394012778908036068975473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G029082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2a87123ddf686bf4 : q11EdgeS002G029082P06AtanShifted.hi = N3.frac (3674710064894221969839124827703913034217173875262693971347967477838234379005514454349860879724706901605556489689685346455079431878901039294158672184415520814619791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G029082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P06AtanShifted_exact : atanS q11EdgeS002G029082P06AtanReduced = q11EdgeS002G029082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G029082P06AtanReduced q11EdgeS002G029082P06AtanRatio q11EdgeS002G029082P06AtanIndex q11EdgeS002G029082P06AtanSeries q11EdgeS002G029082P06AtanShifted
    q11EdgeS002G029082P06AtanIndex_exact q11EdgeS002G029082P06AtanRatio_exact q11EdgeS002G029082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G029082P06AtanSeries.lo = N3.frac (-30365261533703018337388406640159349472099134889239189997615940184859594816498703337292576739316486963025899079348450428274296071351091881996954824383) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9f8aa6389d918131
  have hBridge9 : q11EdgeS002G029082P06AtanSeries.hi = N3.frac (-30365261533434899893756421421398467411057759087898121474385705379358294443114370405291407158126595050536902590654069936013285501001221167392842125633) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fcb69a213fd5d830
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-30365261533703018337388406640159349472099134889239189997615940184859594816498703337292576739316486963025899079348450428274296071351091881996954824383 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (3674710064868652202440818756178642806661735643774923773651280044705426182427857152162277999600573097100945165155806974679968406373899421870394012778908036068975473 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G029082P06AtanSeries.lo) = N3.frac (3674710064868652202440818756178642806661735643774923773651280044705426182427857152162277999600573097100945165155806974679968406373899421870394012778908036068975473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-30365261533434899893756421421398467411057759087898121474385705379358294443114370405291407158126595050536902590654069936013285501001221167392842125633 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (3674710064894221969839124827703913034217173875262693971347967477838234379005514454349860879724706901605556489689685346455079431878901039294158672184415520814619791 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G029082P06AtanSeries.hi) = N3.frac (3674710064894221969839124827703913034217173875262693971347967477838234379005514454349860879724706901605556489689685346455079431878901039294158672184415520814619791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G029082P06AtanShifted.lo = N3.frac (3674710064868652202440818756178642806661735643774923773651280044705426182427857152162277999600573097100945165155806974679968406373899421870394012778908036068975473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8587d2e44eccc1ae
  have hBridge21 : q11EdgeS002G029082P06AtanShifted.hi = N3.frac (3674710064894221969839124827703913034217173875262693971347967477838234379005514454349860879724706901605556489689685346455079431878901039294158672184415520814619791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2a87123ddf686bf4
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3674710064868652202440818756178642806661735643774923773651280044705426182427857152162277999600573097100945165155806974679968406373899421870394012778908036068975473 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (3674710064868652202440818756178642806661735643774923773651280044705426182427857152162277999600573097100945165155806974679968406373899421870394012778908036068975473 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G029082P06AtanSeries.lo) = q11EdgeS002G029082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3674710064894221969839124827703913034217173875262693971347967477838234379005514454349860879724706901605556489689685346455079431878901039294158672184415520814619791 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (3674710064894221969839124827703913034217173875262693971347967477838234379005514454349860879724706901605556489689685346455079431878901039294158672184415520814619791 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G029082P06AtanSeries.hi) = q11EdgeS002G029082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G029082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_473ed57cfaee717c : q11EdgeS002G029082P06AtanPositive.lo = N3.frac (38455581954498754629304185018164218448002427607552223423892263805899536255946482549402116924952241663799692803996258310164539155731214489596703973998334190889116529) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G029082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_09dc9866d941369f : q11EdgeS002G029082P06AtanPositive.hi = N3.frac (38455581954524324396836595974265317103885983254674180534356786477809832803860095209376188214095022035037015146532165143244214088966665555919094440273800115282074767) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G029082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P06AtanPositive_exact : atanP q11EdgeS002G029082P06AtanMagnitude = q11EdgeS002G029082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G029082P06AtanMagnitude q11EdgeS002G029082P06AtanReduced q11EdgeS002G029082P06AtanShifted q11EdgeS002G029082P06AtanPositive
    q11EdgeS002G029082P06AtanReduced_exact q11EdgeS002G029082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P06AtanMagnitude = N3.frac (27309544865760496161) (3765237321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt7 : (1 : Int) * 3765237321875000000 < (27309544865760496161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23544307543885496160 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G029082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G029082P06AtanShifted.lo = N3.frac (3674710064868652202440818756178642806661735643774923773651280044705426182427857152162277999600573097100945165155806974679968406373899421870394012778908036068975473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8587d2e44eccc1ae
  have hBridge24 : q11EdgeS002G029082P06AtanShifted.hi = N3.frac (3674710064894221969839124827703913034217173875262693971347967477838234379005514454349860879724706901605556489689685346455079431878901039294158672184415520814619791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2a87123ddf686bf4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (3674710064894221969839124827703913034217173875262693971347967477838234379005514454349860879724706901605556489689685346455079431878901039294158672184415520814619791 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (38455581954498754629304185018164218448002427607552223423892263805899536255946482549402116924952241663799692803996258310164539155731214489596703973998334190889116529 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082P06AtanShifted.hi) = N3.frac (38455581954498754629304185018164218448002427607552223423892263805899536255946482549402116924952241663799692803996258310164539155731214489596703973998334190889116529) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (3674710064868652202440818756178642806661735643774923773651280044705426182427857152162277999600573097100945165155806974679968406373899421870394012778908036068975473 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (38455581954524324396836595974265317103885983254674180534356786477809832803860095209376188214095022035037015146532165143244214088966665555919094440273800115282074767 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082P06AtanShifted.lo) = N3.frac (38455581954524324396836595974265317103885983254674180534356786477809832803860095209376188214095022035037015146532165143244214088966665555919094440273800115282074767) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G029082P06AtanPositive.lo = N3.frac (38455581954498754629304185018164218448002427607552223423892263805899536255946482549402116924952241663799692803996258310164539155731214489596703973998334190889116529) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_473ed57cfaee717c
  have hBridge46 : q11EdgeS002G029082P06AtanPositive.hi = N3.frac (38455581954524324396836595974265317103885983254674180534356786477809832803860095209376188214095022035037015146532165143244214088966665555919094440273800115282074767) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_09dc9866d941369f
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (38455581954498754629304185018164218448002427607552223423892263805899536255946482549402116924952241663799692803996258310164539155731214489596703973998334190889116529 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (38455581954498754629304185018164218448002427607552223423892263805899536255946482549402116924952241663799692803996258310164539155731214489596703973998334190889116529 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082P06AtanShifted.hi) = q11EdgeS002G029082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (38455581954524324396836595974265317103885983254674180534356786477809832803860095209376188214095022035037015146532165143244214088966665555919094440273800115282074767 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (38455581954524324396836595974265317103885983254674180534356786477809832803860095209376188214095022035037015146532165143244214088966665555919094440273800115282074767 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082P06AtanShifted.lo) = q11EdgeS002G029082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G029082P06AtanValue_exact : atanI q11EdgeS002G029082P06AtanArgument = q11EdgeS002G029082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G029082P06AtanArgument q11EdgeS002G029082P06AtanMagnitude q11EdgeS002G029082P06AtanPositive q11EdgeS002G029082P06AtanValue
    q11EdgeS002G029082P06AtanMagnitude_exact q11EdgeS002G029082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P06AtanArgument = N3.frac (27309544865760496161) (3765237321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt7 : (0 : Int) * 3765237321875000000 ≤ (27309544865760496161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27309544865760496161 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G029082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082P06AtanPositive.lo = N3.frac (38455581954498754629304185018164218448002427607552223423892263805899536255946482549402116924952241663799692803996258310164539155731214489596703973998334190889116529) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_473ed57cfaee717c
  have hBridge10 : q11EdgeS002G029082P06AtanPositive.hi = N3.frac (38455581954524324396836595974265317103885983254674180534356786477809832803860095209376188214095022035037015146532165143244214088966665555919094440273800115282074767) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_09dc9866d941369f
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1576466049152 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (38455581954498754629304185018164218448002427607552223423892263805899536255946482549402116924952241663799692803996258310164539155731214489596703973998334190889116529 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16052115864488151812548178039340814533424954072690240255811594005653876361488765374967439891811686907496957527910829848604245141946653916557237336928423523337109504 rfl
  have hInt13 : (38455581954498754629304185018164218448002427607552223423892263805899536255946482549402116924952241663799692803996258310164539155731214489596703973998334190889116529 : Int) * 1099511627776 < ((1576466049152 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10768861050677533853075305087496568020142093682807430011379477551643805442240547971574763708594005353415824018179059931120916232045034012905546663071576476662890495 rfl
  have hBridge14 : (rdn q11EdgeS002G029082P06AtanPositive.lo) = N3.frac (1576466049152) 1099511627776 := root129_rdn_cert (1576466049152 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1576466049154 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (38455581954524324396836595974265317103885983254674180534356786477809832803860095209376188214095022035037015146532165143244214088966665555919094440273800115282074767 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17345395670737551327420156464997381057598018434897336479567471299726026954611777107670437949015854691852541749535449011534007969681441557095623879050480458705928191 rfl
  have hInt17 : (38455581954524324396836595974265317103885983254674180534356786477809832803860095209376188214095022035037015146532165143244214088966665555919094440273800115282074767 : Int) * 1099511627776 ≤ (1576466049154 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9475581244428134338203326661840001495969029320600333787623600257571654849117536238871765651389837569060239796554440768191153404310246372367160120949519541294071808 rfl
  have hBridge18 : (rup q11EdgeS002G029082P06AtanPositive.hi) = N3.frac (1576466049154) 1099511627776 := root129_rup_cert (1576466049154 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G029082P06AtanValue.lo = N3.frac (12316141009) (8589934592) := rfl
  have hBridge20 : q11EdgeS002G029082P06AtanValue.hi = N3.frac (788233024577) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1576466049152 : Int) * 8589934592 = (12316141009 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G029082P06AtanPositive.lo) = q11EdgeS002G029082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1576466049154 : Int) * 549755813888 = (788233024577 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G029082P06AtanPositive.hi) = q11EdgeS002G029082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G029082P06 : EV := ⟨⟨((-177367123855 : Rat) / 274877906944), ((-709468495417 : Rat) / 1099511627776)⟩, ⟨((371166404163 : Rat) / 1099511627776), ((92791601041 : Rat) / 274877906944)⟩, ⟨((12316141009 : Rat) / 8589934592), ((788233024577 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G029082P06AtU_exact : edge q11EdgeS002G029082P06U q11EdgeS002G029082Y = q11EdgeS002G029082P06 := by
  refine q11Edge082_exact q11EdgeS002G029082P06U q11EdgeS002G029082Y q11EdgeS002G029082P06LogArgument q11EdgeS002G029082P06AtanArgument q11EdgeS002G029082P06LogValue q11EdgeS002G029082P06AtanValue q11EdgeS002G029082P06
    q11EdgeS002G029082P06LogArgument_exact q11EdgeS002G029082P06AtanArgument_exact q11EdgeS002G029082P06LogValue_exact q11EdgeS002G029082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P06U = N3.frac (27309544865760496161) (19669665174960445000) := rfl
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
  have hInt18 : (0 : Int) * 19669665174960445000 ≤ (27309544865760496161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27309544865760496161 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G029082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3933933034992089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3933933034992088 rfl
  have hInt22 : (0 : Int) * 3933933034992089 ≤ (753047464375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 753047464375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G029082P06LogValue.lo = N3.frac (371166404163) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G029082P06LogValue.hi = N3.frac (92791601041) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (371166404163 : Int) * (1099511627776 : Int) = (371166404163 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P06LogValue.lo) = N3.frac (371166404163) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (92791601041 : Int) * (274877906944 : Int) = (92791601041 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P06LogValue.hi) = N3.frac (92791601041) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G029082P06AtanValue.lo = N3.frac (12316141009) (8589934592) := rfl
  have hBridge37 : q11EdgeS002G029082P06AtanValue.hi = N3.frac (788233024577) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((371166404163 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-728345223613 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P06LogValue.lo) - (1 : Rat)) = N3.frac (-728345223613) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21627025574329658718363320320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (27309544865760496161 : Int) * (-728345223613 : Int) * (21627025574329658718363320320000 : Int) = (-19890776562021584643685373049693 : Int) * 19669665174960445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P06LogValue.lo) - (1 : Rat))) = N3.frac (-19890776562021584643685373049693) (21627025574329658718363320320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4224028432486261468430336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (753047464375000 : Int) * (12316141009 : Int) * (4224028432486261468430336 : Int) = (1159329844714050506796875 : Int) * 3933933034992089 * 8589934592 := rfl
  have hBridge52 : (q11EdgeS002G029082Y * q11EdgeS002G029082P06AtanValue.lo) = N3.frac (1159329844714050506796875) (4224028432486261468430336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21627025574329658718363320320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4224028432486261468430336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21627025574329658718363320320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-19890776562021584643685373049693 : Int) * 4224028432486261468430336 + (1159329844714050506796875 : Int) * 21627025574329658718363320320000) * (21627025574329658718363320320000 : Int) = (-13955007757085646048885373049693 : Int) * 21627025574329658718363320320000 * 4224028432486261468430336 := rfl
  have hBridge57 : ((q11EdgeS002G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P06AtanValue.lo)) = N3.frac (-13955007757085646048885373049693) (21627025574329658718363320320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((92791601041 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-182086305903 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P06LogValue.hi) - (1 : Rat)) = N3.frac (-182086305903) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5406756393582414679590830080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (27309544865760496161 : Int) * (-182086305903 : Int) * (5406756393582414679590830080000 : Int) = (-4972694140498568774704903138383 : Int) * 19669665174960445000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P06LogValue.hi) - (1 : Rat))) = N3.frac (-4972694140498568774704903138383) (5406756393582414679590830080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (270337819679120733979541504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (753047464375000 : Int) * (788233024577 : Int) * (270337819679120733979541504 : Int) = (74197110061793363368046875 : Int) * 3933933034992089 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G029082Y * q11EdgeS002G029082P06AtanValue.hi) = N3.frac (74197110061793363368046875) (270337819679120733979541504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5406756393582414679590830080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (270337819679120733979541504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5406756393582414679590830080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4972694140498568774704903138383 : Int) * 270337819679120733979541504 + (74197110061793363368046875 : Int) * 5406756393582414679590830080000) * (5406756393582414679590830080000 : Int) = (-3488751939262701507343965638383 : Int) * 5406756393582414679590830080000 * 270337819679120733979541504 := rfl
  have hBridge77 : ((q11EdgeS002G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P06AtanValue.hi)) = N3.frac (-3488751939262701507343965638383) (5406756393582414679590830080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21627025574329658718363320320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-709468495420 : Int) * 21627025574329658718363320320000 ≤ (-13955007757085646048885373049693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9578860944771000040961167327232 rfl
  have hInt80 : (-13955007757085646048885373049693 : Int) * 1099511627776 < ((-709468495420 : Int)+1) * 21627025574329658718363320320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12048164629558658677402152992767 rfl
  have hBridge81 : (rdn ((q11EdgeS002G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P06AtanValue.lo))) = N3.frac (-709468495420) 1099511627776 := root129_rdn_cert (-709468495420 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5406756393582414679590830080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-709468495417 : Int)-1) * 5406756393582414679590830080000 < (-3488751939262701507343965638383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1157954089690291337793258913791 rfl
  have hInt84 : (-3488751939262701507343965638383 : Int) * 1099511627776 ≤ (-709468495417 : Int) * 5406756393582414679590830080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4248802303892123341797571166208 rfl
  have hBridge85 : (rup ((q11EdgeS002G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P06AtanValue.hi))) = N3.frac (-709468495417) 1099511627776 := root129_rup_cert (-709468495417 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G029082P06.g.lo = N3.frac (-177367123855) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-709468495420 : Int) * 274877906944 = (-177367123855 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P06AtanValue.lo))) = q11EdgeS002G029082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G029082P06.g.hi = N3.frac (-709468495417) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-709468495417 : Int) * 1099511627776 = (-709468495417 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P06AtanValue.hi))) = q11EdgeS002G029082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G029082P06.l.lo = N3.frac (371166404163) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (371166404163 : Int) * 1099511627776 = (371166404163 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P06LogValue.lo) = q11EdgeS002G029082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G029082P06.l.hi = N3.frac (92791601041) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (92791601041 : Int) * 274877906944 = (92791601041 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P06LogValue.hi) = q11EdgeS002G029082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G029082P06.a.lo = N3.frac (12316141009) (8589934592) := rfl
  have hInt107 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (12316141009 : Int) * 8589934592 = (12316141009 : Int) * 8589934592 := rfl
  have hBridge110 : q11EdgeS002G029082P06AtanValue.lo = q11EdgeS002G029082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G029082P06.a.hi = N3.frac (788233024577) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (788233024577 : Int) * 549755813888 = (788233024577 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G029082P06AtanValue.hi = q11EdgeS002G029082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G029082P06_exact : edge (q11EdgeS002G029082X - pinnedEdge 6) q11EdgeS002G029082Y = q11EdgeS002G029082P06 := by
  rw [q11EdgeS002G029082P06U_exact]
  exact q11EdgeS002G029082P06AtU_exact

end Li2Lean.P0.Q11Data
end
