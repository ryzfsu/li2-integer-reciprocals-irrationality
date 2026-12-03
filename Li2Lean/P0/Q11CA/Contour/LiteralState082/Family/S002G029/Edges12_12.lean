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
def q11EdgeS002G029082F03U : Rat := ((115823038153082498661 : Rat) / 19669665174960445000)
def q11EdgeS002G029082F03LogArgument : Rat := ((13429153179100444564883671257295066792921 : Rat) / 386895728095051713413007314598025000000)
def q11EdgeS002G029082F03AtanArgument : Rat := ((115823038153082498661 : Rat) / 3765237321875000000)
theorem q11EdgeS002G029082F03U_exact : q11EdgeS002G029082X + frequencyEdge 3 = q11EdgeS002G029082F03U := by
  have hBridge1 : q11EdgeS002G029082X = N3.frac (46979210040720941161) (19669665174960445000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46979210040720941161 : Int) * 2 + (7 : Int) * 19669665174960445000) * (19669665174960445000 : Int) = (115823038153082498661 : Int) * 19669665174960445000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G029082X + frequencyEdge 3) = N3.frac (115823038153082498661) (19669665174960445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G029082F03U = N3.frac (115823038153082498661) (19669665174960445000) := rfl
  have hInt9 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (115823038153082498661 : Int) * 19669665174960445000 = (115823038153082498661 : Int) * 19669665174960445000 := rfl
  have hBridge12 : (q11EdgeS002G029082X + frequencyEdge 3) = q11EdgeS002G029082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G029082F03LogArgument_exact : q11EdgeS002G029082F03U ^ 2 + q11EdgeS002G029082Y ^ 2 = q11EdgeS002G029082F03LogArgument := by
  have hBridge1 : q11EdgeS002G029082F03U = N3.frac (115823038153082498661) (19669665174960445000) := rfl
  have hInt2 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115823038153082498661 : Int) * (115823038153082498661 : Int) * (386895728095051713413007314598025000000 : Int) = (13414976167010404142530155632295066792921 : Int) * 19669665174960445000 * 19669665174960445000 := rfl
  have hBridge6 : (q11EdgeS002G029082F03U * q11EdgeS002G029082F03U) = N3.frac (13414976167010404142530155632295066792921) (386895728095051713413007314598025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F03U ^ 2) = (q11EdgeS002G029082F03U * q11EdgeS002G029082F03U) := pow_two q11EdgeS002G029082F03U
  have hBridge8 : (q11EdgeS002G029082F03U ^ 2) = N3.frac (13414976167010404142530155632295066792921) (386895728095051713413007314598025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((13414976167010404142530155632295066792921 : Int) * 15475829123802068536520292583921 + (567080483601616894140625000000 : Int) * 386895728095051713413007314598025000000) * (386895728095051713413007314598025000000 : Int) = (13429153179100444564883671257295066792921 : Int) * 386895728095051713413007314598025000000 * 15475829123802068536520292583921 := rfl
  have hBridge21 : ((q11EdgeS002G029082F03U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = N3.frac (13429153179100444564883671257295066792921) (386895728095051713413007314598025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G029082F03LogArgument = N3.frac (13429153179100444564883671257295066792921) (386895728095051713413007314598025000000) := rfl
  have hInt23 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13429153179100444564883671257295066792921 : Int) * 386895728095051713413007314598025000000 = (13429153179100444564883671257295066792921 : Int) * 386895728095051713413007314598025000000 := rfl
  have hBridge26 : ((q11EdgeS002G029082F03U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = q11EdgeS002G029082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G029082F03AtanArgument_exact : q11EdgeS002G029082F03U / q11EdgeS002G029082Y = q11EdgeS002G029082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G029082F03U = N3.frac (115823038153082498661) (19669665174960445000) := rfl
  have hBridge2 : q11EdgeS002G029082Y = N3.frac (753047464375000) (3933933034992089) := rfl
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (753047464375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (115823038153082498661 : Int) * 3933933034992089 * (3765237321875000000 : Int) = (115823038153082498661 : Int) * 19669665174960445000 * (753047464375000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G029082F03U / q11EdgeS002G029082Y) = N3.frac (115823038153082498661) (3765237321875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G029082F03AtanArgument = N3.frac (115823038153082498661) (3765237321875000000) := rfl
  have hInt10 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (115823038153082498661 : Int) * 3765237321875000000 = (115823038153082498661 : Int) * 3765237321875000000 := rfl
  have hBridge13 : (q11EdgeS002G029082F03U / q11EdgeS002G029082Y) = q11EdgeS002G029082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G029082F03LogK : Int := 5
def q11EdgeS002G029082F03LogDown : Rat := ((1192626736949 : Rat) / 1099511627776)
def q11EdgeS002G029082F03LogUp : Rat := ((596313368475 : Rat) / 549755813888)
def q11EdgeS002G029082F03LogY : Rat := ((93115109173 : Rat) / 2292138364725)
theorem q11EdgeS002G029082F03LogK_exact : logRed q11EdgeS002G029082F03LogArgument = q11EdgeS002G029082F03LogK := by
  have hBridge1 : q11EdgeS002G029082F03LogArgument = N3.frac (13429153179100444564883671257295066792921) (386895728095051713413007314598025000000) := rfl
  have hInt2 : (386895728095051713413007314598025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (167307397919173331734585140839148005481 : Int) * 13429153179100444564883671257295066792921 + (-5807240844234138091219457183090551579376 : Int) * 386895728095051713413007314598025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G029082F03LogArgument.num = (13429153179100444564883671257295066792921 : Int) ∧ q11EdgeS002G029082F03LogArgument.den = (386895728095051713413007314598025000000 : Nat) := N3.canonical hInt2 (167307397919173331734585140839148005481) (-5807240844234138091219457183090551579376) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 13429153179100444564883671257295066792921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13429153179100444564883671257295066792921 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13429153179100444564883671257295066792921 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 386895728095051713413007314598025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (386895728095051713413007314598025000000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 386895728095051713413007314598025000000 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12380663299041654829216234067136800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13429153179100444564883671257295066792921 : Int) * 1 * (12380663299041654829216234067136800000000 : Int) = (13429153179100444564883671257295066792921 : Int) * 386895728095051713413007314598025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G029082F03LogArgument / pow2z (5 : Int)) = N3.frac (13429153179100444564883671257295066792921) (12380663299041654829216234067136800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12380663299041654829216234067136800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12380663299041654829216234067136799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13429153179100444564883671257295066792921 : Int) * 3 ≤ (4 : Int) * 12380663299041654829216234067136800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9235193658865285622213922496661999621237 rfl
  have hBridge42 : (q11EdgeS002G029082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12380663299041654829216234067136800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12380663299041654829216234067136799999999 rfl
  have hInt45 : (2 : Int) * 12380663299041654829216234067136800000000 ≤ (13429153179100444564883671257295066792921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15526132939218024036218545637611600378763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G029082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 128 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G029082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G029082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13429153179100444564883671257295066792921 : Int) - (Nat.log2 386895728095051713413007314598025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G029082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G029082F03LogDown_exact : rdn (q11EdgeS002G029082F03LogArgument / pow2z q11EdgeS002G029082F03LogK) = q11EdgeS002G029082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G029082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G029082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G029082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F03LogArgument = N3.frac (13429153179100444564883671257295066792921) (386895728095051713413007314598025000000) := rfl
  have hInt10 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12380663299041654829216234067136800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13429153179100444564883671257295066792921 : Int) * 1 * (12380663299041654829216234067136800000000 : Int) = (13429153179100444564883671257295066792921 : Int) * 386895728095051713413007314598025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F03LogArgument / pow2z q11EdgeS002G029082F03LogK) = N3.frac (13429153179100444564883671257295066792921) (12380663299041654829216234067136800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12380663299041654829216234067136800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1192626736949 : Int) * 12380663299041654829216234067136800000000 ≤ (13429153179100444564883671257295066792921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5684869143172325563790625021589423773696 rfl
  have hInt18 : (13429153179100444564883671257295066792921 : Int) * 1099511627776 < ((1192626736949 : Int)+1) * 12380663299041654829216234067136800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6695794155869329265425609045547376226303 rfl
  have hBridge19 : (rdn (q11EdgeS002G029082F03LogArgument / pow2z q11EdgeS002G029082F03LogK)) = N3.frac (1192626736949) 1099511627776 := root129_rdn_cert (1192626736949 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G029082F03LogDown = N3.frac (1192626736949) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1192626736949 : Int) * 1099511627776 = (1192626736949 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G029082F03LogArgument / pow2z q11EdgeS002G029082F03LogK)) = q11EdgeS002G029082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G029082F03LogUp_exact : rup (q11EdgeS002G029082F03LogArgument / pow2z q11EdgeS002G029082F03LogK) = q11EdgeS002G029082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G029082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G029082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G029082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F03LogArgument = N3.frac (13429153179100444564883671257295066792921) (386895728095051713413007314598025000000) := rfl
  have hInt10 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12380663299041654829216234067136800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13429153179100444564883671257295066792921 : Int) * 1 * (12380663299041654829216234067136800000000 : Int) = (13429153179100444564883671257295066792921 : Int) * 386895728095051713413007314598025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F03LogArgument / pow2z q11EdgeS002G029082F03LogK) = N3.frac (13429153179100444564883671257295066792921) (12380663299041654829216234067136800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12380663299041654829216234067136800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1192626736950 : Int)-1) * 12380663299041654829216234067136800000000 < (13429153179100444564883671257295066792921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5684869143172325563790625021589423773695 rfl
  have hInt18 : (13429153179100444564883671257295066792921 : Int) * 1099511627776 ≤ (1192626736950 : Int) * 12380663299041654829216234067136800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6695794155869329265425609045547376226304 rfl
  have hBridge19 : (rup (q11EdgeS002G029082F03LogArgument / pow2z q11EdgeS002G029082F03LogK)) = N3.frac (1192626736950) 1099511627776 := root129_rup_cert (1192626736950 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G029082F03LogUp = N3.frac (596313368475) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1192626736950 : Int) * 549755813888 = (596313368475 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G029082F03LogArgument / pow2z q11EdgeS002G029082F03LogK)) = q11EdgeS002G029082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G029082F03LogY_exact : logCoordinate q11EdgeS002G029082F03LogDown = q11EdgeS002G029082F03LogY := by
  have hBridge1 : q11EdgeS002G029082F03LogDown = N3.frac (1192626736949) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1192626736949 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (93115109173 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G029082F03LogDown - (1 : Rat)) = N3.frac (93115109173) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1192626736949 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2292138364725 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G029082F03LogDown + (1 : Rat)) = N3.frac (2292138364725) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93115109173 : Int) * 1099511627776 * (2292138364725 : Int) = (93115109173 : Int) * 1099511627776 * (2292138364725 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G029082F03LogDown - (1 : Rat)) / (q11EdgeS002G029082F03LogDown + (1 : Rat))) = N3.frac (93115109173) (2292138364725) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G029082F03LogDown = ((q11EdgeS002G029082F03LogDown - (1 : Rat)) / (q11EdgeS002G029082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G029082F03LogDown = N3.frac (93115109173) (2292138364725) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G029082F03LogY = N3.frac (93115109173) (2292138364725) := rfl
  have hInt23 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93115109173 : Int) * 2292138364725 = (93115109173 : Int) * 2292138364725 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G029082F03LogDown = q11EdgeS002G029082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G029082F03LogH0 : Rat := ((308416853110372494934711449385747060722687988254186353861716076008539103129156515106364780252698529998017317792401323844292668 : Rat) / 308247119931241084897427917582266509517773583717953749610787209012143154345941600583728956605822390698528716304492950439453125)
def q11EdgeS002G029082F03LogH1 : Rat := ((19576111597003382364608900256555097585267074591199110161111298762902052514205373716570387797327574767 : Rat) / 58670172760298951523827034003434206008480771294328294969536354404132328501415515993098180694580078125)
def q11EdgeS002G029082F03LogH2 : Rat := ((2236031889850660604120771264119582813819054841396181984766213672153130849248 : Rat) / 11166979183750863483647144431827498757063161890593209880926246280516845703125)
def q11EdgeS002G029082F03LogH3 : Rat := ((304028180788540417085850768432864815636361965969287 : Rat) / 2125465431980256710976772973648385165989549436328125)
def q11EdgeS002G029082F03LogH4 : Rat := ((6430101658388096194030804 : Rat) / 57792881113486168367581875)
def q11EdgeS002G029082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082F03LogP1 : Rat := ((8670423556299708743929 : Rat) / 5253898283044197124325625)
def q11EdgeS002G029082F03LogP2 : Rat := ((75176244645636888642692172514235498894357041 : Rat) / 27603447168574762480217830826602404753111031640625)
def q11EdgeS002G029082F03LogP3 : Rat := ((651809882449679929766190123429572131654286943006188213024167154089 : Rat) / 145025703685076149138274603010746737104716388189522206245795406240478515625)
def q11EdgeS002G029082F03LogP4 : Rat := ((5651467759020648968854703131856615497841345296296093096530814770694385536757352786275681 : Rat) / 761950295588298071738013428616028649460789237588679155448524083170549720797604103806469879150390625)
def q11EdgeS002G029082F03LogP5 : Rat := ((49000619185480960613376247537466445144271196104322589744606232665732637477214429902680908715571448742429090649 : Rat) / 4003209349756377725940622306263201422308747840492905839101132584573287718778462345243233202673018061019853458499908447265625)
def q11EdgeS002G029082F03LogP6 : Rat := ((424856122859065568119549383118915375083808244796388316919118865069161244875399864390151586622902706038235991848797157250761469419921 : Rat) / 21032454729351509743951567135486390296467584003421346919464397945496527902593282555299781783121643390409481636841816282632802322478353977203369140625)
theorem q11EdgeS002G029082F03LogH6_exact : hsum (q11EdgeS002G029082F03LogY ^ 2) 6 0 = q11EdgeS002G029082F03LogH6 := by
  have hBridge1 : q11EdgeS002G029082F03LogY = N3.frac (93115109173) (2292138364725) := rfl
  have hInt2 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93115109173 : Int) * (93115109173 : Int) * (5253898283044197124325625 : Int) = (8670423556299708743929 : Int) * 2292138364725 * 2292138364725 := rfl
  have hBridge6 : (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogY) = N3.frac (8670423556299708743929) (5253898283044197124325625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F03LogY ^ 2) = (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogY) := pow_two q11EdgeS002G029082F03LogY
  have hBridge8 : (q11EdgeS002G029082F03LogY ^ 2) = N3.frac (8670423556299708743929) (5253898283044197124325625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G029082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G029082F03LogH5_exact : hsum (q11EdgeS002G029082F03LogY ^ 2) 5 1 = q11EdgeS002G029082F03LogH5 := by
  have hBridge1 : q11EdgeS002G029082F03LogY = N3.frac (93115109173) (2292138364725) := rfl
  have hInt2 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93115109173 : Int) * (93115109173 : Int) * (5253898283044197124325625 : Int) = (8670423556299708743929 : Int) * 2292138364725 * 2292138364725 := rfl
  have hBridge6 : (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogY) = N3.frac (8670423556299708743929) (5253898283044197124325625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F03LogY ^ 2) = (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogY) := pow_two q11EdgeS002G029082F03LogY
  have hBridge8 : (q11EdgeS002G029082F03LogY ^ 2) = N3.frac (8670423556299708743929) (5253898283044197124325625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8670423556299708743929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5253898283044197124325625 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G029082F03LogY ^ 2) * q11EdgeS002G029082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082F03LogY ^ 2) * q11EdgeS002G029082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082F03LogY ^ 2) * q11EdgeS002G029082F03LogH6)) = q11EdgeS002G029082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082F03LogY ^ 2) 5 0 q11EdgeS002G029082F03LogH6 q11EdgeS002G029082F03LogH5 q11EdgeS002G029082F03LogH6_exact hBridge32
theorem q11EdgeS002G029082F03LogH4_exact : hsum (q11EdgeS002G029082F03LogY ^ 2) 4 2 = q11EdgeS002G029082F03LogH4 := by
  have hBridge1 : q11EdgeS002G029082F03LogY = N3.frac (93115109173) (2292138364725) := rfl
  have hInt2 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93115109173 : Int) * (93115109173 : Int) * (5253898283044197124325625 : Int) = (8670423556299708743929 : Int) * 2292138364725 * 2292138364725 := rfl
  have hBridge6 : (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogY) = N3.frac (8670423556299708743929) (5253898283044197124325625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F03LogY ^ 2) = (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogY) := pow_two q11EdgeS002G029082F03LogY
  have hBridge8 : (q11EdgeS002G029082F03LogY ^ 2) = N3.frac (8670423556299708743929) (5253898283044197124325625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F03LogH4 = N3.frac (6430101658388096194030804) (57792881113486168367581875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57792881113486168367581875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8670423556299708743929 : Int) * (1 : Int) * (57792881113486168367581875 : Int) = (8670423556299708743929 : Int) * 5253898283044197124325625 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G029082F03LogY ^ 2) * q11EdgeS002G029082F03LogH5) = N3.frac (8670423556299708743929) (57792881113486168367581875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57792881113486168367581875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (57792881113486168367581875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57792881113486168367581875 + (8670423556299708743929 : Int) * 9) * (57792881113486168367581875 : Int) = (6430101658388096194030804 : Int) * 9 * 57792881113486168367581875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082F03LogY ^ 2) * q11EdgeS002G029082F03LogH5)) = N3.frac (6430101658388096194030804) (57792881113486168367581875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57792881113486168367581875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57792881113486168367581875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6430101658388096194030804 : Int) * 57792881113486168367581875 = (6430101658388096194030804 : Int) * 57792881113486168367581875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082F03LogY ^ 2) * q11EdgeS002G029082F03LogH5)) = q11EdgeS002G029082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082F03LogY ^ 2) 4 1 q11EdgeS002G029082F03LogH5 q11EdgeS002G029082F03LogH4 q11EdgeS002G029082F03LogH5_exact hBridge32
theorem q11EdgeS002G029082F03LogH3_exact : hsum (q11EdgeS002G029082F03LogY ^ 2) 3 3 = q11EdgeS002G029082F03LogH3 := by
  have hBridge1 : q11EdgeS002G029082F03LogY = N3.frac (93115109173) (2292138364725) := rfl
  have hInt2 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93115109173 : Int) * (93115109173 : Int) * (5253898283044197124325625 : Int) = (8670423556299708743929 : Int) * 2292138364725 * 2292138364725 := rfl
  have hBridge6 : (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogY) = N3.frac (8670423556299708743929) (5253898283044197124325625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F03LogY ^ 2) = (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogY) := pow_two q11EdgeS002G029082F03LogY
  have hBridge8 : (q11EdgeS002G029082F03LogY ^ 2) = N3.frac (8670423556299708743929) (5253898283044197124325625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F03LogH3 = N3.frac (304028180788540417085850768432864815636361965969287) (2125465431980256710976772973648385165989549436328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082F03LogH4 = N3.frac (6430101658388096194030804) (57792881113486168367581875) := rfl
  have hInt19 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57792881113486168367581875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (303637918854322387282396139092626452284221348046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8670423556299708743929 : Int) * (6430101658388096194030804 : Int) * (303637918854322387282396139092626452284221348046875 : Int) = (55751704888289971922089905748337621734373988916 : Int) * 5253898283044197124325625 * 57792881113486168367581875 := rfl
  have hBridge23 : ((q11EdgeS002G029082F03LogY ^ 2) * q11EdgeS002G029082F03LogH4) = N3.frac (55751704888289971922089905748337621734373988916) (303637918854322387282396139092626452284221348046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (303637918854322387282396139092626452284221348046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2125465431980256710976772973648385165989549436328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 303637918854322387282396139092626452284221348046875 + (55751704888289971922089905748337621734373988916 : Int) * 7) * (2125465431980256710976772973648385165989549436328125 : Int) = (304028180788540417085850768432864815636361965969287 : Int) * 7 * 303637918854322387282396139092626452284221348046875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082F03LogY ^ 2) * q11EdgeS002G029082F03LogH4)) = N3.frac (304028180788540417085850768432864815636361965969287) (2125465431980256710976772973648385165989549436328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2125465431980256710976772973648385165989549436328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2125465431980256710976772973648385165989549436328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (304028180788540417085850768432864815636361965969287 : Int) * 2125465431980256710976772973648385165989549436328125 = (304028180788540417085850768432864815636361965969287 : Int) * 2125465431980256710976772973648385165989549436328125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082F03LogY ^ 2) * q11EdgeS002G029082F03LogH4)) = q11EdgeS002G029082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082F03LogY ^ 2) 3 2 q11EdgeS002G029082F03LogH4 q11EdgeS002G029082F03LogH3 q11EdgeS002G029082F03LogH4_exact hBridge32
theorem q11EdgeS002G029082F03LogH2_exact : hsum (q11EdgeS002G029082F03LogY ^ 2) 2 4 = q11EdgeS002G029082F03LogH2 := by
  have hBridge1 : q11EdgeS002G029082F03LogY = N3.frac (93115109173) (2292138364725) := rfl
  have hInt2 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93115109173 : Int) * (93115109173 : Int) * (5253898283044197124325625 : Int) = (8670423556299708743929 : Int) * 2292138364725 * 2292138364725 := rfl
  have hBridge6 : (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogY) = N3.frac (8670423556299708743929) (5253898283044197124325625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F03LogY ^ 2) = (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogY) := pow_two q11EdgeS002G029082F03LogY
  have hBridge8 : (q11EdgeS002G029082F03LogY ^ 2) = N3.frac (8670423556299708743929) (5253898283044197124325625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F03LogH2 = N3.frac (2236031889850660604120771264119582813819054841396181984766213672153130849248) (11166979183750863483647144431827498757063161890593209880926246280516845703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082F03LogH3 = N3.frac (304028180788540417085850768432864815636361965969287) (2125465431980256710976772973648385165989549436328125) := rfl
  have hInt19 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2125465431980256710976772973648385165989549436328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11166979183750863483647144431827498757063161890593209880926246280516845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8670423556299708743929 : Int) * (304028180788540417085850768432864815636361965969287 : Int) * (11166979183750863483647144431827498757063161890593209880926246280516845703125 : Int) = (2636053100487907391342377754083062406422463277540008580964416049761708623 : Int) * 5253898283044197124325625 * 2125465431980256710976772973648385165989549436328125 := rfl
  have hBridge23 : ((q11EdgeS002G029082F03LogY ^ 2) * q11EdgeS002G029082F03LogH3) = N3.frac (2636053100487907391342377754083062406422463277540008580964416049761708623) (11166979183750863483647144431827498757063161890593209880926246280516845703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11166979183750863483647144431827498757063161890593209880926246280516845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11166979183750863483647144431827498757063161890593209880926246280516845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11166979183750863483647144431827498757063161890593209880926246280516845703125 + (2636053100487907391342377754083062406422463277540008580964416049761708623 : Int) * 5) * (11166979183750863483647144431827498757063161890593209880926246280516845703125 : Int) = (2236031889850660604120771264119582813819054841396181984766213672153130849248 : Int) * 5 * 11166979183750863483647144431827498757063161890593209880926246280516845703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082F03LogY ^ 2) * q11EdgeS002G029082F03LogH3)) = N3.frac (2236031889850660604120771264119582813819054841396181984766213672153130849248) (11166979183750863483647144431827498757063161890593209880926246280516845703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11166979183750863483647144431827498757063161890593209880926246280516845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11166979183750863483647144431827498757063161890593209880926246280516845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2236031889850660604120771264119582813819054841396181984766213672153130849248 : Int) * 11166979183750863483647144431827498757063161890593209880926246280516845703125 = (2236031889850660604120771264119582813819054841396181984766213672153130849248 : Int) * 11166979183750863483647144431827498757063161890593209880926246280516845703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082F03LogY ^ 2) * q11EdgeS002G029082F03LogH3)) = q11EdgeS002G029082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082F03LogY ^ 2) 2 3 q11EdgeS002G029082F03LogH3 q11EdgeS002G029082F03LogH2 q11EdgeS002G029082F03LogH3_exact hBridge32
theorem q11EdgeS002G029082F03LogH1_exact : hsum (q11EdgeS002G029082F03LogY ^ 2) 1 5 = q11EdgeS002G029082F03LogH1 := by
  have hBridge1 : q11EdgeS002G029082F03LogY = N3.frac (93115109173) (2292138364725) := rfl
  have hInt2 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93115109173 : Int) * (93115109173 : Int) * (5253898283044197124325625 : Int) = (8670423556299708743929 : Int) * 2292138364725 * 2292138364725 := rfl
  have hBridge6 : (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogY) = N3.frac (8670423556299708743929) (5253898283044197124325625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F03LogY ^ 2) = (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogY) := pow_two q11EdgeS002G029082F03LogY
  have hBridge8 : (q11EdgeS002G029082F03LogY ^ 2) = N3.frac (8670423556299708743929) (5253898283044197124325625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F03LogH1 = N3.frac (19576111597003382364608900256555097585267074591199110161111298762902052514205373716570387797327574767) (58670172760298951523827034003434206008480771294328294969536354404132328501415515993098180694580078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082F03LogH2 = N3.frac (2236031889850660604120771264119582813819054841396181984766213672153130849248) (11166979183750863483647144431827498757063161890593209880926246280516845703125) := rfl
  have hInt19 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11166979183750863483647144431827498757063161890593209880926246280516845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58670172760298951523827034003434206008480771294328294969536354404132328501415515993098180694580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8670423556299708743929 : Int) * (2236031889850660604120771264119582813819054841396181984766213672153130849248 : Int) * (58670172760298951523827034003434206008480771294328294969536354404132328501415515993098180694580078125 : Int) = (19387343570398523333222255410362249106817493089678504599180628191276347066868385537660899134215392 : Int) * 5253898283044197124325625 * 11166979183750863483647144431827498757063161890593209880926246280516845703125 := rfl
  have hBridge23 : ((q11EdgeS002G029082F03LogY ^ 2) * q11EdgeS002G029082F03LogH2) = N3.frac (19387343570398523333222255410362249106817493089678504599180628191276347066868385537660899134215392) (58670172760298951523827034003434206008480771294328294969536354404132328501415515993098180694580078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58670172760298951523827034003434206008480771294328294969536354404132328501415515993098180694580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58670172760298951523827034003434206008480771294328294969536354404132328501415515993098180694580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58670172760298951523827034003434206008480771294328294969536354404132328501415515993098180694580078125 + (19387343570398523333222255410362249106817493089678504599180628191276347066868385537660899134215392 : Int) * 3) * (58670172760298951523827034003434206008480771294328294969536354404132328501415515993098180694580078125 : Int) = (19576111597003382364608900256555097585267074591199110161111298762902052514205373716570387797327574767 : Int) * 3 * 58670172760298951523827034003434206008480771294328294969536354404132328501415515993098180694580078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082F03LogY ^ 2) * q11EdgeS002G029082F03LogH2)) = N3.frac (19576111597003382364608900256555097585267074591199110161111298762902052514205373716570387797327574767) (58670172760298951523827034003434206008480771294328294969536354404132328501415515993098180694580078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58670172760298951523827034003434206008480771294328294969536354404132328501415515993098180694580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58670172760298951523827034003434206008480771294328294969536354404132328501415515993098180694580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19576111597003382364608900256555097585267074591199110161111298762902052514205373716570387797327574767 : Int) * 58670172760298951523827034003434206008480771294328294969536354404132328501415515993098180694580078125 = (19576111597003382364608900256555097585267074591199110161111298762902052514205373716570387797327574767 : Int) * 58670172760298951523827034003434206008480771294328294969536354404132328501415515993098180694580078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082F03LogY ^ 2) * q11EdgeS002G029082F03LogH2)) = q11EdgeS002G029082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082F03LogY ^ 2) 1 4 q11EdgeS002G029082F03LogH2 q11EdgeS002G029082F03LogH1 q11EdgeS002G029082F03LogH2_exact hBridge32
theorem q11EdgeS002G029082F03LogH0_exact : hsum (q11EdgeS002G029082F03LogY ^ 2) 0 6 = q11EdgeS002G029082F03LogH0 := by
  have hBridge1 : q11EdgeS002G029082F03LogY = N3.frac (93115109173) (2292138364725) := rfl
  have hInt2 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93115109173 : Int) * (93115109173 : Int) * (5253898283044197124325625 : Int) = (8670423556299708743929 : Int) * 2292138364725 * 2292138364725 := rfl
  have hBridge6 : (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogY) = N3.frac (8670423556299708743929) (5253898283044197124325625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F03LogY ^ 2) = (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogY) := pow_two q11EdgeS002G029082F03LogY
  have hBridge8 : (q11EdgeS002G029082F03LogY ^ 2) = N3.frac (8670423556299708743929) (5253898283044197124325625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F03LogH0 = N3.frac (308416853110372494934711449385747060722687988254186353861716076008539103129156515106364780252698529998017317792401323844292668) (308247119931241084897427917582266509517773583717953749610787209012143154345941600583728956605822390698528716304492950439453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082F03LogH1 = N3.frac (19576111597003382364608900256555097585267074591199110161111298762902052514205373716570387797327574767) (58670172760298951523827034003434206008480771294328294969536354404132328501415515993098180694580078125) := rfl
  have hInt19 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58670172760298951523827034003434206008480771294328294969536354404132328501415515993098180694580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (308247119931241084897427917582266509517773583717953749610787209012143154345941600583728956605822390698528716304492950439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8670423556299708743929 : Int) * (19576111597003382364608900256555097585267074591199110161111298762902052514205373716570387797327574767 : Int) * (308247119931241084897427917582266509517773583717953749610787209012143154345941600583728956605822390698528716304492950439453125 : Int) = (169733179131410037283531803480551204914404536232604250928866996395948783214914522635823646876139299488601487908373404839543 : Int) * 5253898283044197124325625 * 58670172760298951523827034003434206008480771294328294969536354404132328501415515993098180694580078125 := rfl
  have hBridge23 : ((q11EdgeS002G029082F03LogY ^ 2) * q11EdgeS002G029082F03LogH1) = N3.frac (169733179131410037283531803480551204914404536232604250928866996395948783214914522635823646876139299488601487908373404839543) (308247119931241084897427917582266509517773583717953749610787209012143154345941600583728956605822390698528716304492950439453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (308247119931241084897427917582266509517773583717953749610787209012143154345941600583728956605822390698528716304492950439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (308247119931241084897427917582266509517773583717953749610787209012143154345941600583728956605822390698528716304492950439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 308247119931241084897427917582266509517773583717953749610787209012143154345941600583728956605822390698528716304492950439453125 + (169733179131410037283531803480551204914404536232604250928866996395948783214914522635823646876139299488601487908373404839543 : Int) * 1) * (308247119931241084897427917582266509517773583717953749610787209012143154345941600583728956605822390698528716304492950439453125 : Int) = (308416853110372494934711449385747060722687988254186353861716076008539103129156515106364780252698529998017317792401323844292668 : Int) * 1 * 308247119931241084897427917582266509517773583717953749610787209012143154345941600583728956605822390698528716304492950439453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082F03LogY ^ 2) * q11EdgeS002G029082F03LogH1)) = N3.frac (308416853110372494934711449385747060722687988254186353861716076008539103129156515106364780252698529998017317792401323844292668) (308247119931241084897427917582266509517773583717953749610787209012143154345941600583728956605822390698528716304492950439453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (308247119931241084897427917582266509517773583717953749610787209012143154345941600583728956605822390698528716304492950439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (308247119931241084897427917582266509517773583717953749610787209012143154345941600583728956605822390698528716304492950439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (308416853110372494934711449385747060722687988254186353861716076008539103129156515106364780252698529998017317792401323844292668 : Int) * 308247119931241084897427917582266509517773583717953749610787209012143154345941600583728956605822390698528716304492950439453125 = (308416853110372494934711449385747060722687988254186353861716076008539103129156515106364780252698529998017317792401323844292668 : Int) * 308247119931241084897427917582266509517773583717953749610787209012143154345941600583728956605822390698528716304492950439453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082F03LogY ^ 2) * q11EdgeS002G029082F03LogH1)) = q11EdgeS002G029082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082F03LogY ^ 2) 0 5 q11EdgeS002G029082F03LogH1 q11EdgeS002G029082F03LogH0 q11EdgeS002G029082F03LogH1_exact hBridge32
theorem q11EdgeS002G029082F03LogP0_exact : (q11EdgeS002G029082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G029082F03LogP0 := by
  have hBridge1 : q11EdgeS002G029082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G029082F03LogP1_exact : (q11EdgeS002G029082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G029082F03LogP1 := by
  have hBridge1 : q11EdgeS002G029082F03LogP1 = N3.frac (8670423556299708743929) (5253898283044197124325625) := rfl
  have hBridge2 : q11EdgeS002G029082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082F03LogY = N3.frac (93115109173) (2292138364725) := rfl
  have hInt4 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93115109173 : Int) * (93115109173 : Int) * (5253898283044197124325625 : Int) = (8670423556299708743929 : Int) * 2292138364725 * 2292138364725 := rfl
  have hBridge8 : (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogY) = N3.frac (8670423556299708743929) (5253898283044197124325625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F03LogY ^ 2) = (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogY) := pow_two q11EdgeS002G029082F03LogY
  have hBridge10 : (q11EdgeS002G029082F03LogY ^ 2) = N3.frac (8670423556299708743929) (5253898283044197124325625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8670423556299708743929 : Int) * (5253898283044197124325625 : Int) = (8670423556299708743929 : Int) * 1 * 5253898283044197124325625 := rfl
  have hBridge15 : (q11EdgeS002G029082F03LogP0 * (q11EdgeS002G029082F03LogY ^ 2)) = N3.frac (8670423556299708743929) (5253898283044197124325625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8670423556299708743929 : Int) * 5253898283044197124325625 = (8670423556299708743929 : Int) * 5253898283044197124325625 := rfl
  have hBridge19 : (q11EdgeS002G029082F03LogP0 * (q11EdgeS002G029082F03LogY ^ 2)) = q11EdgeS002G029082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F03LogY ^ 2) 0 q11EdgeS002G029082F03LogP0 q11EdgeS002G029082F03LogP1 q11EdgeS002G029082F03LogP0_exact hBridge19
theorem q11EdgeS002G029082F03LogP2_exact : (q11EdgeS002G029082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G029082F03LogP2 := by
  have hBridge1 : q11EdgeS002G029082F03LogP2 = N3.frac (75176244645636888642692172514235498894357041) (27603447168574762480217830826602404753111031640625) := rfl
  have hBridge2 : q11EdgeS002G029082F03LogP1 = N3.frac (8670423556299708743929) (5253898283044197124325625) := rfl
  have hBridge3 : q11EdgeS002G029082F03LogY = N3.frac (93115109173) (2292138364725) := rfl
  have hInt4 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93115109173 : Int) * (93115109173 : Int) * (5253898283044197124325625 : Int) = (8670423556299708743929 : Int) * 2292138364725 * 2292138364725 := rfl
  have hBridge8 : (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogY) = N3.frac (8670423556299708743929) (5253898283044197124325625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F03LogY ^ 2) = (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogY) := pow_two q11EdgeS002G029082F03LogY
  have hBridge10 : (q11EdgeS002G029082F03LogY ^ 2) = N3.frac (8670423556299708743929) (5253898283044197124325625) := hBridge9.trans hBridge8
  have hInt11 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27603447168574762480217830826602404753111031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8670423556299708743929 : Int) * (8670423556299708743929 : Int) * (27603447168574762480217830826602404753111031640625 : Int) = (75176244645636888642692172514235498894357041 : Int) * 5253898283044197124325625 * 5253898283044197124325625 := rfl
  have hBridge15 : (q11EdgeS002G029082F03LogP1 * (q11EdgeS002G029082F03LogY ^ 2)) = N3.frac (75176244645636888642692172514235498894357041) (27603447168574762480217830826602404753111031640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27603447168574762480217830826602404753111031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27603447168574762480217830826602404753111031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75176244645636888642692172514235498894357041 : Int) * 27603447168574762480217830826602404753111031640625 = (75176244645636888642692172514235498894357041 : Int) * 27603447168574762480217830826602404753111031640625 := rfl
  have hBridge19 : (q11EdgeS002G029082F03LogP1 * (q11EdgeS002G029082F03LogY ^ 2)) = q11EdgeS002G029082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F03LogY ^ 2) 1 q11EdgeS002G029082F03LogP1 q11EdgeS002G029082F03LogP2 q11EdgeS002G029082F03LogP1_exact hBridge19
theorem q11EdgeS002G029082F03LogP3_exact : (q11EdgeS002G029082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G029082F03LogP3 := by
  have hBridge1 : q11EdgeS002G029082F03LogP3 = N3.frac (651809882449679929766190123429572131654286943006188213024167154089) (145025703685076149138274603010746737104716388189522206245795406240478515625) := rfl
  have hBridge2 : q11EdgeS002G029082F03LogP2 = N3.frac (75176244645636888642692172514235498894357041) (27603447168574762480217830826602404753111031640625) := rfl
  have hBridge3 : q11EdgeS002G029082F03LogY = N3.frac (93115109173) (2292138364725) := rfl
  have hInt4 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93115109173 : Int) * (93115109173 : Int) * (5253898283044197124325625 : Int) = (8670423556299708743929 : Int) * 2292138364725 * 2292138364725 := rfl
  have hBridge8 : (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogY) = N3.frac (8670423556299708743929) (5253898283044197124325625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F03LogY ^ 2) = (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogY) := pow_two q11EdgeS002G029082F03LogY
  have hBridge10 : (q11EdgeS002G029082F03LogY ^ 2) = N3.frac (8670423556299708743929) (5253898283044197124325625) := hBridge9.trans hBridge8
  have hInt11 : (27603447168574762480217830826602404753111031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (145025703685076149138274603010746737104716388189522206245795406240478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75176244645636888642692172514235498894357041 : Int) * (8670423556299708743929 : Int) * (145025703685076149138274603010746737104716388189522206245795406240478515625 : Int) = (651809882449679929766190123429572131654286943006188213024167154089 : Int) * 27603447168574762480217830826602404753111031640625 * 5253898283044197124325625 := rfl
  have hBridge15 : (q11EdgeS002G029082F03LogP2 * (q11EdgeS002G029082F03LogY ^ 2)) = N3.frac (651809882449679929766190123429572131654286943006188213024167154089) (145025703685076149138274603010746737104716388189522206245795406240478515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145025703685076149138274603010746737104716388189522206245795406240478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (145025703685076149138274603010746737104716388189522206245795406240478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (651809882449679929766190123429572131654286943006188213024167154089 : Int) * 145025703685076149138274603010746737104716388189522206245795406240478515625 = (651809882449679929766190123429572131654286943006188213024167154089 : Int) * 145025703685076149138274603010746737104716388189522206245795406240478515625 := rfl
  have hBridge19 : (q11EdgeS002G029082F03LogP2 * (q11EdgeS002G029082F03LogY ^ 2)) = q11EdgeS002G029082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F03LogY ^ 2) 2 q11EdgeS002G029082F03LogP2 q11EdgeS002G029082F03LogP3 q11EdgeS002G029082F03LogP2_exact hBridge19
theorem q11EdgeS002G029082F03LogP4_exact : (q11EdgeS002G029082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G029082F03LogP4 := by
  have hBridge1 : q11EdgeS002G029082F03LogP4 = N3.frac (5651467759020648968854703131856615497841345296296093096530814770694385536757352786275681) (761950295588298071738013428616028649460789237588679155448524083170549720797604103806469879150390625) := rfl
  have hBridge2 : q11EdgeS002G029082F03LogP3 = N3.frac (651809882449679929766190123429572131654286943006188213024167154089) (145025703685076149138274603010746737104716388189522206245795406240478515625) := rfl
  have hBridge3 : q11EdgeS002G029082F03LogY = N3.frac (93115109173) (2292138364725) := rfl
  have hInt4 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93115109173 : Int) * (93115109173 : Int) * (5253898283044197124325625 : Int) = (8670423556299708743929 : Int) * 2292138364725 * 2292138364725 := rfl
  have hBridge8 : (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogY) = N3.frac (8670423556299708743929) (5253898283044197124325625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F03LogY ^ 2) = (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogY) := pow_two q11EdgeS002G029082F03LogY
  have hBridge10 : (q11EdgeS002G029082F03LogY ^ 2) = N3.frac (8670423556299708743929) (5253898283044197124325625) := hBridge9.trans hBridge8
  have hInt11 : (145025703685076149138274603010746737104716388189522206245795406240478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (761950295588298071738013428616028649460789237588679155448524083170549720797604103806469879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (651809882449679929766190123429572131654286943006188213024167154089 : Int) * (8670423556299708743929 : Int) * (761950295588298071738013428616028649460789237588679155448524083170549720797604103806469879150390625 : Int) = (5651467759020648968854703131856615497841345296296093096530814770694385536757352786275681 : Int) * 145025703685076149138274603010746737104716388189522206245795406240478515625 * 5253898283044197124325625 := rfl
  have hBridge15 : (q11EdgeS002G029082F03LogP3 * (q11EdgeS002G029082F03LogY ^ 2)) = N3.frac (5651467759020648968854703131856615497841345296296093096530814770694385536757352786275681) (761950295588298071738013428616028649460789237588679155448524083170549720797604103806469879150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (761950295588298071738013428616028649460789237588679155448524083170549720797604103806469879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (761950295588298071738013428616028649460789237588679155448524083170549720797604103806469879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5651467759020648968854703131856615497841345296296093096530814770694385536757352786275681 : Int) * 761950295588298071738013428616028649460789237588679155448524083170549720797604103806469879150390625 = (5651467759020648968854703131856615497841345296296093096530814770694385536757352786275681 : Int) * 761950295588298071738013428616028649460789237588679155448524083170549720797604103806469879150390625 := rfl
  have hBridge19 : (q11EdgeS002G029082F03LogP3 * (q11EdgeS002G029082F03LogY ^ 2)) = q11EdgeS002G029082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F03LogY ^ 2) 3 q11EdgeS002G029082F03LogP3 q11EdgeS002G029082F03LogP4 q11EdgeS002G029082F03LogP3_exact hBridge19
theorem q11EdgeS002G029082F03LogP5_exact : (q11EdgeS002G029082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G029082F03LogP5 := by
  have hBridge1 : q11EdgeS002G029082F03LogP5 = N3.frac (49000619185480960613376247537466445144271196104322589744606232665732637477214429902680908715571448742429090649) (4003209349756377725940622306263201422308747840492905839101132584573287718778462345243233202673018061019853458499908447265625) := rfl
  have hBridge2 : q11EdgeS002G029082F03LogP4 = N3.frac (5651467759020648968854703131856615497841345296296093096530814770694385536757352786275681) (761950295588298071738013428616028649460789237588679155448524083170549720797604103806469879150390625) := rfl
  have hBridge3 : q11EdgeS002G029082F03LogY = N3.frac (93115109173) (2292138364725) := rfl
  have hInt4 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93115109173 : Int) * (93115109173 : Int) * (5253898283044197124325625 : Int) = (8670423556299708743929 : Int) * 2292138364725 * 2292138364725 := rfl
  have hBridge8 : (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogY) = N3.frac (8670423556299708743929) (5253898283044197124325625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F03LogY ^ 2) = (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogY) := pow_two q11EdgeS002G029082F03LogY
  have hBridge10 : (q11EdgeS002G029082F03LogY ^ 2) = N3.frac (8670423556299708743929) (5253898283044197124325625) := hBridge9.trans hBridge8
  have hInt11 : (761950295588298071738013428616028649460789237588679155448524083170549720797604103806469879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4003209349756377725940622306263201422308747840492905839101132584573287718778462345243233202673018061019853458499908447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5651467759020648968854703131856615497841345296296093096530814770694385536757352786275681 : Int) * (8670423556299708743929 : Int) * (4003209349756377725940622306263201422308747840492905839101132584573287718778462345243233202673018061019853458499908447265625 : Int) = (49000619185480960613376247537466445144271196104322589744606232665732637477214429902680908715571448742429090649 : Int) * 761950295588298071738013428616028649460789237588679155448524083170549720797604103806469879150390625 * 5253898283044197124325625 := rfl
  have hBridge15 : (q11EdgeS002G029082F03LogP4 * (q11EdgeS002G029082F03LogY ^ 2)) = N3.frac (49000619185480960613376247537466445144271196104322589744606232665732637477214429902680908715571448742429090649) (4003209349756377725940622306263201422308747840492905839101132584573287718778462345243233202673018061019853458499908447265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4003209349756377725940622306263201422308747840492905839101132584573287718778462345243233202673018061019853458499908447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4003209349756377725940622306263201422308747840492905839101132584573287718778462345243233202673018061019853458499908447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49000619185480960613376247537466445144271196104322589744606232665732637477214429902680908715571448742429090649 : Int) * 4003209349756377725940622306263201422308747840492905839101132584573287718778462345243233202673018061019853458499908447265625 = (49000619185480960613376247537466445144271196104322589744606232665732637477214429902680908715571448742429090649 : Int) * 4003209349756377725940622306263201422308747840492905839101132584573287718778462345243233202673018061019853458499908447265625 := rfl
  have hBridge19 : (q11EdgeS002G029082F03LogP4 * (q11EdgeS002G029082F03LogY ^ 2)) = q11EdgeS002G029082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F03LogY ^ 2) 4 q11EdgeS002G029082F03LogP4 q11EdgeS002G029082F03LogP5 q11EdgeS002G029082F03LogP4_exact hBridge19
theorem q11EdgeS002G029082F03LogP6_exact : (q11EdgeS002G029082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G029082F03LogP6 := by
  have hBridge1 : q11EdgeS002G029082F03LogP6 = N3.frac (424856122859065568119549383118915375083808244796388316919118865069161244875399864390151586622902706038235991848797157250761469419921) (21032454729351509743951567135486390296467584003421346919464397945496527902593282555299781783121643390409481636841816282632802322478353977203369140625) := rfl
  have hBridge2 : q11EdgeS002G029082F03LogP5 = N3.frac (49000619185480960613376247537466445144271196104322589744606232665732637477214429902680908715571448742429090649) (4003209349756377725940622306263201422308747840492905839101132584573287718778462345243233202673018061019853458499908447265625) := rfl
  have hBridge3 : q11EdgeS002G029082F03LogY = N3.frac (93115109173) (2292138364725) := rfl
  have hInt4 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93115109173 : Int) * (93115109173 : Int) * (5253898283044197124325625 : Int) = (8670423556299708743929 : Int) * 2292138364725 * 2292138364725 := rfl
  have hBridge8 : (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogY) = N3.frac (8670423556299708743929) (5253898283044197124325625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F03LogY ^ 2) = (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogY) := pow_two q11EdgeS002G029082F03LogY
  have hBridge10 : (q11EdgeS002G029082F03LogY ^ 2) = N3.frac (8670423556299708743929) (5253898283044197124325625) := hBridge9.trans hBridge8
  have hInt11 : (4003209349756377725940622306263201422308747840492905839101132584573287718778462345243233202673018061019853458499908447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21032454729351509743951567135486390296467584003421346919464397945496527902593282555299781783121643390409481636841816282632802322478353977203369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49000619185480960613376247537466445144271196104322589744606232665732637477214429902680908715571448742429090649 : Int) * (8670423556299708743929 : Int) * (21032454729351509743951567135486390296467584003421346919464397945496527902593282555299781783121643390409481636841816282632802322478353977203369140625 : Int) = (424856122859065568119549383118915375083808244796388316919118865069161244875399864390151586622902706038235991848797157250761469419921 : Int) * 4003209349756377725940622306263201422308747840492905839101132584573287718778462345243233202673018061019853458499908447265625 * 5253898283044197124325625 := rfl
  have hBridge15 : (q11EdgeS002G029082F03LogP5 * (q11EdgeS002G029082F03LogY ^ 2)) = N3.frac (424856122859065568119549383118915375083808244796388316919118865069161244875399864390151586622902706038235991848797157250761469419921) (21032454729351509743951567135486390296467584003421346919464397945496527902593282555299781783121643390409481636841816282632802322478353977203369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21032454729351509743951567135486390296467584003421346919464397945496527902593282555299781783121643390409481636841816282632802322478353977203369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21032454729351509743951567135486390296467584003421346919464397945496527902593282555299781783121643390409481636841816282632802322478353977203369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (424856122859065568119549383118915375083808244796388316919118865069161244875399864390151586622902706038235991848797157250761469419921 : Int) * 21032454729351509743951567135486390296467584003421346919464397945496527902593282555299781783121643390409481636841816282632802322478353977203369140625 = (424856122859065568119549383118915375083808244796388316919118865069161244875399864390151586622902706038235991848797157250761469419921 : Int) * 21032454729351509743951567135486390296467584003421346919464397945496527902593282555299781783121643390409481636841816282632802322478353977203369140625 := rfl
  have hBridge19 : (q11EdgeS002G029082F03LogP5 * (q11EdgeS002G029082F03LogY ^ 2)) = q11EdgeS002G029082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F03LogY ^ 2) 5 q11EdgeS002G029082F03LogP5 q11EdgeS002G029082F03LogP6 q11EdgeS002G029082F03LogP5_exact hBridge19
def q11EdgeS002G029082F03LogPositive : QI := ⟨((3899998544151 : Rat) / 1099511627776), ((3899998544153 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G029082F03LogPositive_exact : logPos q11EdgeS002G029082F03LogArgument q11EdgeS002G029082F03LogK = q11EdgeS002G029082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G029082F03LogArgument q11EdgeS002G029082F03LogK q11EdgeS002G029082F03LogDown q11EdgeS002G029082F03LogUp q11EdgeS002G029082F03LogY q11EdgeS002G029082F03LogH0 q11EdgeS002G029082F03LogP6 q11EdgeS002G029082F03LogPositive
    q11EdgeS002G029082F03LogDown_exact q11EdgeS002G029082F03LogUp_exact q11EdgeS002G029082F03LogY_exact q11EdgeS002G029082F03LogH0_exact q11EdgeS002G029082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F03LogDown = N3.frac (1192626736949) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G029082F03LogUp = N3.frac (596313368475) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G029082F03LogY = N3.frac (93115109173) (2292138364725) := rfl
  have hBridge7 : q11EdgeS002G029082F03LogH0 = N3.frac (308416853110372494934711449385747060722687988254186353861716076008539103129156515106364780252698529998017317792401323844292668) (308247119931241084897427917582266509517773583717953749610787209012143154345941600583728956605822390698528716304492950439453125) := rfl
  have hBridge8 : q11EdgeS002G029082F03LogP6 = N3.frac (424856122859065568119549383118915375083808244796388316919118865069161244875399864390151586622902706038235991848797157250761469419921) (21032454729351509743951567135486390296467584003421346919464397945496527902593282555299781783121643390409481636841816282632802322478353977203369140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1192626736949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1192626736948 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G029082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2292138364725 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2292138364724 rfl
  have hInt15 : (0 : Int) * 2292138364725 ≤ (93115109173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93115109173 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G029082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (308247119931241084897427917582266509517773583717953749610787209012143154345941600583728956605822390698528716304492950439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (706545049410385894776525321365578432785203190506073393256051898485040592470109857302337596037100221029515662253633916590578556060791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93115109173 : Int) * (308416853110372494934711449385747060722687988254186353861716076008539103129156515106364780252698529998017317792401323844292668 : Int) * (706545049410385894776525321365578432785203190506073393256051898485040592470109857302337596037100221029515662253633916590578556060791015625 : Int) = (28718268948165439484542046116806901349356952304304304014120502562664284668110914823533380220392178148621998019784084619591039833783443564 : Int) * 2292138364725 * 308247119931241084897427917582266509517773583717953749610787209012143154345941600583728956605822390698528716304492950439453125 := rfl
  have hBridge21 : (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogH0) = N3.frac (28718268948165439484542046116806901349356952304304304014120502562664284668110914823533380220392178148621998019784084619591039833783443564) (706545049410385894776525321365578432785203190506073393256051898485040592470109857302337596037100221029515662253633916590578556060791015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (706545049410385894776525321365578432785203190506073393256051898485040592470109857302337596037100221029515662253633916590578556060791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (706545049410385894776525321365578432785203190506073393256051898485040592470109857302337596037100221029515662253633916590578556060791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (28718268948165439484542046116806901349356952304304304014120502562664284668110914823533380220392178148621998019784084619591039833783443564 : Int) * (706545049410385894776525321365578432785203190506073393256051898485040592470109857302337596037100221029515662253633916590578556060791015625 : Int) = (57436537896330878969084092233613802698713904608608608028241005125328569336221829647066760440784356297243996039568169239182079667566887128 : Int) * 1 * 706545049410385894776525321365578432785203190506073393256051898485040592470109857302337596037100221029515662253633916590578556060791015625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogH0)) = N3.frac (57436537896330878969084092233613802698713904608608608028241005125328569336221829647066760440784356297243996039568169239182079667566887128) (706545049410385894776525321365578432785203190506073393256051898485040592470109857302337596037100221029515662253633916590578556060791015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21032454729351509743951567135486390296467584003421346919464397945496527902593282555299781783121643390409481636841816282632802322478353977203369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (48209296389488362004211048553534827171638315941573774933138041379647061144815500763074711198513788286647793987205517087572829933089716394516630470752716064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93115109173 : Int) * (424856122859065568119549383118915375083808244796388316919118865069161244875399864390151586622902706038235991848797157250761469419921 : Int) * (48209296389488362004211048553534827171638315941573774933138041379647061144815500763074711198513788286647793987205517087572829933089716394516630470752716064453125 : Int) = (39560524262839391268217109124682608392277048738813207286025476131878805512113445154718360054410751854907470693338685406136702762417844896035333 : Int) * 2292138364725 * 21032454729351509743951567135486390296467584003421346919464397945496527902593282555299781783121643390409481636841816282632802322478353977203369140625 := rfl
  have hBridge31 : (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogP6) = N3.frac (39560524262839391268217109124682608392277048738813207286025476131878805512113445154718360054410751854907470693338685406136702762417844896035333) (48209296389488362004211048553534827171638315941573774933138041379647061144815500763074711198513788286647793987205517087572829933089716394516630470752716064453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2292138364725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (93115109173 : Int) * (93115109173 : Int) * (5253898283044197124325625 : Int) = (8670423556299708743929 : Int) * 2292138364725 * 2292138364725 := rfl
  have hBridge36 : (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogY) = N3.frac (8670423556299708743929) (5253898283044197124325625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G029082F03LogY ^ 2) = (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogY) := pow_two q11EdgeS002G029082F03LogY
  have hBridge38 : (q11EdgeS002G029082F03LogY ^ 2) = N3.frac (8670423556299708743929) (5253898283044197124325625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5253898283044197124325625 - (8670423556299708743929 : Int) * 1) * (5253898283044197124325625 : Int) = (5245227859487897415581696 : Int) * 1 * 5253898283044197124325625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G029082F03LogY ^ 2)) = N3.frac (5245227859487897415581696) (5253898283044197124325625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (48209296389488362004211048553534827171638315941573774933138041379647061144815500763074711198513788286647793987205517087572829933089716394516630470752716064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5253898283044197124325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (48129737365592326270413534754823538437905745434946284025199914854001322510522752398573051703613097234236743183509373036048456417002766991360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5245227859487897415581696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (39560524262839391268217109124682608392277048738813207286025476131878805512113445154718360054410751854907470693338685406136702762417844896035333 : Int) * 5253898283044197124325625 * (48129737365592326270413534754823538437905745434946284025199914854001322510522752398573051703613097234236743183509373036048456417002766991360000000000000000000000 : Int) = (39560524262839391268217109124682608392277048738813207286025476131878805512113445154718360054410751854907470693338685406136702762417844896035333 : Int) * 48209296389488362004211048553534827171638315941573774933138041379647061144815500763074711198513788286647793987205517087572829933089716394516630470752716064453125 * (5245227859487897415581696 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogP6) / ((1 : Rat) - (q11EdgeS002G029082F03LogY ^ 2))) = N3.frac (39560524262839391268217109124682608392277048738813207286025476131878805512113445154718360054410751854907470693338685406136702762417844896035333) (48129737365592326270413534754823538437905745434946284025199914854001322510522752398573051703613097234236743183509373036048456417002766991360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (48129737365592326270413534754823538437905745434946284025199914854001322510522752398573051703613097234236743183509373036048456417002766991360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24064868682796163135206767377411769218952872717473142012599957427000661255261376199286525851806548617118371591754686518024228208501383495680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (39560524262839391268217109124682608392277048738813207286025476131878805512113445154718360054410751854907470693338685406136702762417844896035333 : Int) * (24064868682796163135206767377411769218952872717473142012599957427000661255261376199286525851806548617118371591754686518024228208501383495680000000000000000000000 : Int) = (39560524262839391268217109124682608392277048738813207286025476131878805512113445154718360054410751854907470693338685406136702762417844896035333 : Int) * 1 * 48129737365592326270413534754823538437905745434946284025199914854001322510522752398573051703613097234236743183509373036048456417002766991360000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogP6) / ((1 : Rat) - (q11EdgeS002G029082F03LogY ^ 2)))) = N3.frac (39560524262839391268217109124682608392277048738813207286025476131878805512113445154718360054410751854907470693338685406136702762417844896035333) (24064868682796163135206767377411769218952872717473142012599957427000661255261376199286525851806548617118371591754686518024228208501383495680000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G029082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G029082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G029082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G029082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((596313368475 : Int) * 1099511627776 - (1192626736949 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G029082F03LogUp - q11EdgeS002G029082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1192626736949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1192626736949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1192626736949 : Int) = (1 : Int) * 1099511627776 * (1192626736949 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G029082F03LogUp - q11EdgeS002G029082F03LogDown) / q11EdgeS002G029082F03LogDown) = N3.frac (1) (1192626736949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (706545049410385894776525321365578432785203190506073393256051898485040592470109857302337596037100221029515662253633916590578556060791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24064868682796163135206767377411769218952872717473142012599957427000661255261376199286525851806548617118371591754686518024228208501383495680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (617664962858434853803640362686902076619790399748477311656732240626350305551708655781687496863034747839371537521703620629288524018202176389120000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((57436537896330878969084092233613802698713904608608608028241005125328569336221829647066760440784356297243996039568169239182079667566887128 : Int) * 24064868682796163135206767377411769218952872717473142012599957427000661255261376199286525851806548617118371591754686518024228208501383495680000000000000000000000 - (39560524262839391268217109124682608392277048738813207286025476131878805512113445154718360054410751854907470693338685406136702762417844896035333 : Int) * 706545049410385894776525321365578432785203190506073393256051898485040592470109857302337596037100221029515662253633916590578556060791015625) * (617664962858434853803640362686902076619790399748477311656732240626350305551708655781687496863034747839371537521703620629288524018202176389120000000000000000000000 : Int) = (50211288121061185426309387000341413224665140213927903684000513855206250436047632346930780775231299967486989809866609363315230480005640287087846020550808017561301 : Int) * 706545049410385894776525321365578432785203190506073393256051898485040592470109857302337596037100221029515662253633916590578556060791015625 * 24064868682796163135206767377411769218952872717473142012599957427000661255261376199286525851806548617118371591754686518024228208501383495680000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogP6) / ((1 : Rat) - (q11EdgeS002G029082F03LogY ^ 2))))) = N3.frac (50211288121061185426309387000341413224665140213927903684000513855206250436047632346930780775231299967486989809866609363315230480005640287087846020550808017561301) (617664962858434853803640362686902076619790399748477311656732240626350305551708655781687496863034747839371537521703620629288524018202176389120000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G029082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (617664962858434853803640362686902076619790399748477311656732240626350305551708655781687496863034747839371537521703620629288524018202176389120000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (617664962858434853803640362686902076619790399748477311656732240626350305551708655781687496863034747839371537521703620629288524018202176389120000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((50211288121061185426309387000341413224665140213927903684000513855206250436047632346930780775231299967486989809866609363315230480005640287087846020550808017561301 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 617664962858434853803640362686902076619790399748477311656732240626350305551708655781687496863034747839371537521703620629288524018202176389120000000000000000000000) * (617664962858434853803640362686902076619790399748477311656732240626350305551708655781687496863034747839371537521703620629288524018202176389120000000000000000000000 : Int) = (2190874925800998469783867927560441211178960803027818577292462153132553367205780725658187682008158965668705404579729215500287855659081910626690668419893858979276501 : Int) * 617664962858434853803640362686902076619790399748477311656732240626350305551708655781687496863034747839371537521703620629288524018202176389120000000000000000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogP6) / ((1 : Rat) - (q11EdgeS002G029082F03LogY ^ 2))))) + ((q11EdgeS002G029082F03LogK : Rat) * L2.lo)) = N3.frac (2190874925800998469783867927560441211178960803027818577292462153132553367205780725658187682008158965668705404579729215500287855659081910626690668419893858979276501) (617664962858434853803640362686902076619790399748477311656732240626350305551708655781687496863034747839371537521703620629288524018202176389120000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (706545049410385894776525321365578432785203190506073393256051898485040592470109857302337596037100221029515662253633916590578556060791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24064868682796163135206767377411769218952872717473142012599957427000661255261376199286525851806548617118371591754686518024228208501383495680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (370598977715060912282184217612141245971874239849086386994039344375810183331025193469012498117820848703622922513022172377573114410921305833472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((57436537896330878969084092233613802698713904608608608028241005125328569336221829647066760440784356297243996039568169239182079667566887128 : Int) * 24064868682796163135206767377411769218952872717473142012599957427000661255261376199286525851806548617118371591754686518024228208501383495680000000000000000000000 + (39560524262839391268217109124682608392277048738813207286025476131878805512113445154718360054410751854907470693338685406136702762417844896035333 : Int) * 706545049410385894776525321365578432785203190506073393256051898485040592470109857302337596037100221029515662253633916590578556060791015625) * (370598977715060912282184217612141245971874239849086386994039344375810183331025193469012498117820848703622922513022172377573114410921305833472000000000000000000000 : Int) = (30126772872636712474249779495658098995886045168581080692533409468570534671213244270025678238232890745817683561771122749139235642834894681263152694800107608425037 : Int) * 706545049410385894776525321365578432785203190506073393256051898485040592470109857302337596037100221029515662253633916590578556060791015625 * 24064868682796163135206767377411769218952872717473142012599957427000661255261376199286525851806548617118371591754686518024228208501383495680000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogP6) / ((1 : Rat) - (q11EdgeS002G029082F03LogY ^ 2))))) = N3.frac (30126772872636712474249779495658098995886045168581080692533409468570534671213244270025678238232890745817683561771122749139235642834894681263152694800107608425037) (370598977715060912282184217612141245971874239849086386994039344375810183331025193469012498117820848703622922513022172377573114410921305833472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (370598977715060912282184217612141245971874239849086386994039344375810183331025193469012498117820848703622922513022172377573114410921305833472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1192626736949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (370598977715060912282184217612141245971874239849086386994039344375810183331025193469012498117820848703622922513022172377573114410921305833472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((30126772872636712474249779495658098995886045168581080692533409468570534671213244270025678238232890745817683561771122749139235642834894681263152694800107608425037 : Int) * 1192626736949 + (1 : Int) * 370598977715060912282184217612141245971874239849086386994039344375810183331025193469012498117820848703622922513022172377573114410921305833472000000000000000000000) * (370598977715060912282184217612141245971874239849086386994039344375810183331025193469012498117820848703622922513022172377573114410921305833472000000000000000000000 : Int) = (30126772872947454273199494593340518040625224630104063798677506022903768832679813106110576613364105261973137478135527610077387510115578377391152694800107608425037 : Int) * 370598977715060912282184217612141245971874239849086386994039344375810183331025193469012498117820848703622922513022172377573114410921305833472000000000000000000000 * 1192626736949 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogP6) / ((1 : Rat) - (q11EdgeS002G029082F03LogY ^ 2))))) + ((q11EdgeS002G029082F03LogUp - q11EdgeS002G029082F03LogDown) / q11EdgeS002G029082F03LogDown)) = N3.frac (30126772872947454273199494593340518040625224630104063798677506022903768832679813106110576613364105261973137478135527610077387510115578377391152694800107608425037) (370598977715060912282184217612141245971874239849086386994039344375810183331025193469012498117820848703622922513022172377573114410921305833472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G029082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (370598977715060912282184217612141245971874239849086386994039344375810183331025193469012498117820848703622922513022172377573114410921305833472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (370598977715060912282184217612141245971874239849086386994039344375810183331025193469012498117820848703622922513022172377573114410921305833472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((30126772872947454273199494593340518040625224630104063798677506022903768832679813106110576613364105261973137478135527610077387510115578377391152694800107608425037 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 370598977715060912282184217612141245971874239849086386994039344375810183331025193469012498117820848703622922513022172377573114410921305833472000000000000000000000) * (370598977715060912282184217612141245971874239849086386994039344375810183331025193469012498117820848703622922513022172377573114410921305833472000000000000000000000 : Int) = (1314524955480909824889587613817975701374613543406499174193613860788557470829489865814743768269775830650049248830642195535779077230126451443040711706460544714621517 : Int) * 370598977715060912282184217612141245971874239849086386994039344375810183331025193469012498117820848703622922513022172377573114410921305833472000000000000000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogP6) / ((1 : Rat) - (q11EdgeS002G029082F03LogY ^ 2))))) + ((q11EdgeS002G029082F03LogUp - q11EdgeS002G029082F03LogDown) / q11EdgeS002G029082F03LogDown)) + ((q11EdgeS002G029082F03LogK : Rat) * L2.hi)) = N3.frac (1314524955480909824889587613817975701374613543406499174193613860788557470829489865814743768269775830650049248830642195535779077230126451443040711706460544714621517) (370598977715060912282184217612141245971874239849086386994039344375810183331025193469012498117820848703622922513022172377573114410921305833472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (617664962858434853803640362686902076619790399748477311656732240626350305551708655781687496863034747839371537521703620629288524018202176389120000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3899998544151 : Int) * 617664962858434853803640362686902076619790399748477311656732240626350305551708655781687496863034747839371537521703620629288524018202176389120000000000000000000000 ≤ (2190874925800998469783867927560441211178960803027818577292462153132553367205780725658187682008158965668705404579729215500287855659081910626690668419893858979276501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101630813471836634480647274650946407389081288937492504857122251420052026274000575028236834092390598636123888494136230361600328921103030349854747450499465295691776 rfl
  have hInt114 : (2190874925800998469783867927560441211178960803027818577292462153132553367205780725658187682008158965668705404579729215500287855659081910626690668419893858979276501 : Int) * 1099511627776 < ((3899998544151 : Int)+1) * 617664962858434853803640362686902076619790399748477311656732240626350305551708655781687496863034747839371537521703620629288524018202176389120000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 516034149386598219322993088035955669230709110810984806799609989206298279277708080753450662770644149203247649027567390267688195097099146039265252549500534704308223 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogP6) / ((1 : Rat) - (q11EdgeS002G029082F03LogY ^ 2))))) + ((q11EdgeS002G029082F03LogK : Rat) * L2.lo))) = N3.frac (3899998544151) 1099511627776 := root129_rdn_cert (3899998544151 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (370598977715060912282184217612141245971874239849086386994039344375810183331025193469012498117820848703622922513022172377573114410921305833472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3899998544153 : Int)-1) * 370598977715060912282184217612141245971874239849086386994039344375810183331025193469012498117820848703622922513022172377573114410921305833472000000000000000000000 < (1314524955480909824889587613817975701374613543406499174193613860788557470829489865814743768269775830650049248830642195535779077230126451443040711706460544714621517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32045073302172248348116497915748123546565611185037692154399550163566882881855926059412549775707467583487426743398996089928132872772123952228214693137544424456191 rfl
  have hInt118 : (1314524955480909824889587613817975701374613543406499174193613860788557470829489865814743768269775830650049248830642195535779077230126451443040711706460544714621517 : Int) * 1099511627776 ≤ (3899998544153 : Int) * 370598977715060912282184217612141245971874239849086386994039344375810183331025193469012498117820848703622922513022172377573114410921305833472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 338553904412888663934067719696393122425308628664048694839639794212243300449169267409599948342113381120135495769623176287644981538149181881243785306862455575543808 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogP6) / ((1 : Rat) - (q11EdgeS002G029082F03LogY ^ 2))))) + ((q11EdgeS002G029082F03LogUp - q11EdgeS002G029082F03LogDown) / q11EdgeS002G029082F03LogDown)) + ((q11EdgeS002G029082F03LogK : Rat) * L2.hi))) = N3.frac (3899998544153) 1099511627776 := root129_rup_cert (3899998544153 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G029082F03LogPositive.lo = N3.frac (3899998544151) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G029082F03LogPositive.hi = N3.frac (3899998544153) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3899998544151 : Int) * 1099511627776 = (3899998544151 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogP6) / ((1 : Rat) - (q11EdgeS002G029082F03LogY ^ 2))))) + ((q11EdgeS002G029082F03LogK : Rat) * L2.lo))) = q11EdgeS002G029082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3899998544153 : Int) * 1099511627776 = (3899998544153 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G029082F03LogY * q11EdgeS002G029082F03LogP6) / ((1 : Rat) - (q11EdgeS002G029082F03LogY ^ 2))))) + ((q11EdgeS002G029082F03LogUp - q11EdgeS002G029082F03LogDown) / q11EdgeS002G029082F03LogDown)) + ((q11EdgeS002G029082F03LogK : Rat) * L2.hi))) = q11EdgeS002G029082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G029082F03LogValue : QI := ⟨((3899998544151 : Rat) / 1099511627776), ((3899998544153 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G029082F03LogValue_exact : logI q11EdgeS002G029082F03LogArgument = q11EdgeS002G029082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G029082F03LogArgument q11EdgeS002G029082F03LogK q11EdgeS002G029082F03LogPositive q11EdgeS002G029082F03LogValue q11EdgeS002G029082F03LogK_exact q11EdgeS002G029082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F03LogArgument = N3.frac (13429153179100444564883671257295066792921) (386895728095051713413007314598025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (386895728095051713413007314598025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386895728095051713413007314598024999999 rfl
  have hInt7 : (0 : Int) * 386895728095051713413007314598025000000 < (13429153179100444564883671257295066792921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13429153179100444564883671257295066792920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G029082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082F03LogPositive.lo = N3.frac (3899998544151) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G029082F03LogPositive.hi = N3.frac (3899998544153) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G029082F03LogValue.lo = N3.frac (3899998544151) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G029082F03LogValue.hi = N3.frac (3899998544153) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3899998544151 : Int) * 1099511627776 = (3899998544151 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G029082F03LogPositive.lo = q11EdgeS002G029082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3899998544153 : Int) * 1099511627776 = (3899998544153 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G029082F03LogPositive.hi = q11EdgeS002G029082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G029082F03AtanMagnitude : Rat := ((115823038153082498661 : Rat) / 3765237321875000000)
def q11EdgeS002G029082F03AtanReduced : Rat := ((3765237321875000000 : Rat) / 115823038153082498661)
def q11EdgeS002G029082F03AtanRatio : Rat := ((3765237321875000000 : Rat) / 115823038153082498661)
def q11EdgeS002G029082F03AtanDown : Rat := ((8935878135 : Rat) / 274877906944)
def q11EdgeS002G029082F03AtanUp : Rat := ((35743512541 : Rat) / 1099511627776)
def q11EdgeS002G029082F03AtanIndex : Nat := 0
theorem q11EdgeS002G029082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G029082F03AtanArgument = q11EdgeS002G029082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G029082F03AtanArgument = N3.frac (115823038153082498661) (3765237321875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt5 : (0 : Int) * 3765237321875000000 ≤ (115823038153082498661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115823038153082498661 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G029082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G029082F03AtanMagnitude = N3.frac (115823038153082498661) (3765237321875000000) := rfl
  have hInt8 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (115823038153082498661 : Int) * 3765237321875000000 = (115823038153082498661 : Int) * 3765237321875000000 := rfl
  have hBridge11 : q11EdgeS002G029082F03AtanArgument = q11EdgeS002G029082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G029082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G029082F03AtanMagnitude = q11EdgeS002G029082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G029082F03AtanMagnitude = N3.frac (115823038153082498661) (3765237321875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt5 : (1 : Int) * 3765237321875000000 < (115823038153082498661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112057800831207498660 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G029082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (115823038153082498661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (115823038153082498661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3765237321875000000 * (115823038153082498661 : Int) = (3765237321875000000 : Int) * 1 * (115823038153082498661 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G029082F03AtanMagnitude) = N3.frac (3765237321875000000) (115823038153082498661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G029082F03AtanReduced = N3.frac (3765237321875000000) (115823038153082498661) := rfl
  have hInt14 : (115823038153082498661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (115823038153082498661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3765237321875000000 : Int) * 115823038153082498661 = (3765237321875000000 : Int) * 115823038153082498661 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G029082F03AtanMagnitude) = q11EdgeS002G029082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G029082F03AtanIndex_exact : atIdx q11EdgeS002G029082F03AtanReduced = q11EdgeS002G029082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G029082F03AtanReduced = N3.frac (3765237321875000000) (115823038153082498661) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (115823038153082498661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115823038153082498660 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3765237321875000000 : Int) * 8 < (1 : Int) * 115823038153082498661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85701139578082498660 rfl
  have hBridge13 : q11EdgeS002G029082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G029082F03AtanIndex]
theorem q11EdgeS002G029082F03AtanRatio_exact : (q11EdgeS002G029082F03AtanReduced - (q11EdgeS002G029082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G029082F03AtanReduced * ((q11EdgeS002G029082F03AtanIndex : Rat) / 4)) = q11EdgeS002G029082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G029082F03AtanReduced = N3.frac (3765237321875000000) (115823038153082498661) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G029082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G029082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G029082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G029082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (115823038153082498661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (115823038153082498661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3765237321875000000 : Int) * 1 - (0 : Int) * 115823038153082498661) * (115823038153082498661 : Int) = (3765237321875000000 : Int) * 115823038153082498661 * 1 := rfl
  have hBridge16 : (q11EdgeS002G029082F03AtanReduced - ((q11EdgeS002G029082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (3765237321875000000) (115823038153082498661) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (115823038153082498661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3765237321875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 115823038153082498661 * 1 := rfl
  have hBridge22 : (q11EdgeS002G029082F03AtanReduced * ((q11EdgeS002G029082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G029082F03AtanReduced * ((q11EdgeS002G029082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (115823038153082498661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (115823038153082498661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3765237321875000000 : Int) * 1 * (115823038153082498661 : Int) = (3765237321875000000 : Int) * 115823038153082498661 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G029082F03AtanReduced - ((q11EdgeS002G029082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082F03AtanReduced * ((q11EdgeS002G029082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3765237321875000000) (115823038153082498661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G029082F03AtanRatio = N3.frac (3765237321875000000) (115823038153082498661) := rfl
  have hInt35 : (115823038153082498661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (115823038153082498661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3765237321875000000 : Int) * 115823038153082498661 = (3765237321875000000 : Int) * 115823038153082498661 := rfl
  have hBridge38 : ((q11EdgeS002G029082F03AtanReduced - ((q11EdgeS002G029082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082F03AtanReduced * ((q11EdgeS002G029082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G029082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G029082F03AtanDown_exact : rdn q11EdgeS002G029082F03AtanRatio = q11EdgeS002G029082F03AtanDown := by
  have hBridge1 : q11EdgeS002G029082F03AtanRatio = N3.frac (3765237321875000000) (115823038153082498661) := rfl
  have hInt2 : 0 < (115823038153082498661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (35743512540 : Int) * 115823038153082498661 ≤ (3765237321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92125371856013291060 rfl
  have hInt4 : (3765237321875000000 : Int) * 1099511627776 < ((35743512540 : Int)+1) * 115823038153082498661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23697666297069207600 rfl
  have hBridge5 : (rdn q11EdgeS002G029082F03AtanRatio) = N3.frac (35743512540) 1099511627776 := root129_rdn_cert (35743512540 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082F03AtanDown = N3.frac (8935878135) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35743512540 : Int) * 274877906944 = (8935878135 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G029082F03AtanRatio) = q11EdgeS002G029082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G029082F03AtanUp_exact : rup q11EdgeS002G029082F03AtanRatio = q11EdgeS002G029082F03AtanUp := by
  have hBridge1 : q11EdgeS002G029082F03AtanRatio = N3.frac (3765237321875000000) (115823038153082498661) := rfl
  have hInt2 : 0 < (115823038153082498661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((35743512541 : Int)-1) * 115823038153082498661 < (3765237321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92125371856013291059 rfl
  have hInt4 : (3765237321875000000 : Int) * 1099511627776 ≤ (35743512541 : Int) * 115823038153082498661 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23697666297069207601 rfl
  have hBridge5 : (rup q11EdgeS002G029082F03AtanRatio) = N3.frac (35743512541) 1099511627776 := root129_rup_cert (35743512541 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082F03AtanUp = N3.frac (35743512541) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35743512541 : Int) * 1099511627776 = (35743512541 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G029082F03AtanRatio) = q11EdgeS002G029082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G029082F03AtanH0 : Rat := ((189555399271625640500046334444408078873746970802296250158590527647646978411868615874961008744328592369821299222016777 : Rat) / (77 * 2 ^ 380))
def q11EdgeS002G029082F03AtanH1 : Rat := ((2508038210622761041198624215339081326907623788189825308371805356099678923027040380402743703637 : Rat) / (231 * 2 ^ 304))
def q11EdgeS002G029082F03AtanH2 : Rat := ((33189602450148060376084566974456700040478650084623314920038747159284237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS002G029082F03AtanH3 : Rat := ((62747324969971811171590495430373410206871645031 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G029082F03AtanH4 : Rat := ((830417851722665417906471 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G029082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082F03AtanP1 : Rat := ((79849918043571078225 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G029082F03AtanP2 : Rat := ((6376009411565018048774109957689069150625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G029082F03AtanP3 : Rat := ((509123828958504547697768301721129251494957770939316182640625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G029082F03AtanP4 : Rat := ((40653496016365687714056409602189135931490480175189683390595506840593058937890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G029082F03AtanP5 : Rat := ((3246178325091443477029807013704288379459992432685651805741014591614414885444736275593617838369140625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G029082F03AtanP6 : Rat := ((259207073213368593877323737615944015398996476029979630007426526040268767082839685149092803895497813783055982597900390625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G029082F03AtanH6_exact : hsum (-q11EdgeS002G029082F03AtanDown ^ 2) 6 0 = q11EdgeS002G029082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G029082F03AtanDown = N3.frac (8935878135) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8935878135 : Int) * (8935878135 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (79849918043571078225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanDown) = N3.frac (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F03AtanDown ^ 2) = (q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanDown) := pow_two q11EdgeS002G029082F03AtanDown
  have hBridge8 : (q11EdgeS002G029082F03AtanDown ^ 2) = N3.frac (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F03AtanDown ^ 2)) = N3.frac (-79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G029082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G029082F03AtanH5_exact : hsum (-q11EdgeS002G029082F03AtanDown ^ 2) 5 1 = q11EdgeS002G029082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G029082F03AtanDown = N3.frac (8935878135) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8935878135 : Int) * (8935878135 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (79849918043571078225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanDown) = N3.frac (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F03AtanDown ^ 2) = (q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanDown) := pow_two q11EdgeS002G029082F03AtanDown
  have hBridge8 : (q11EdgeS002G029082F03AtanDown ^ 2) = N3.frac (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F03AtanDown ^ 2)) = N3.frac (-79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-79849918043571078225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082F03AtanDown ^ 2)) * q11EdgeS002G029082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082F03AtanDown ^ 2)) * q11EdgeS002G029082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082F03AtanDown ^ 2)) * q11EdgeS002G029082F03AtanH6)) = q11EdgeS002G029082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082F03AtanDown ^ 2) 5 0 q11EdgeS002G029082F03AtanH6 q11EdgeS002G029082F03AtanH5 q11EdgeS002G029082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1dc8a7f60f13edfe : q11EdgeS002G029082F03AtanH4 = N3.frac (830417851722665417906471) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G029082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F03AtanH4_exact : hsum (-q11EdgeS002G029082F03AtanDown ^ 2) 4 2 = q11EdgeS002G029082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G029082F03AtanDown = N3.frac (8935878135) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8935878135 : Int) * (8935878135 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (79849918043571078225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanDown) = N3.frac (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F03AtanDown ^ 2) = (q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanDown) := pow_two q11EdgeS002G029082F03AtanDown
  have hBridge8 : (q11EdgeS002G029082F03AtanDown ^ 2) = N3.frac (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F03AtanDown ^ 2)) = N3.frac (-79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F03AtanH4 = N3.frac (830417851722665417906471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1dc8a7f60f13edfe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-79849918043571078225 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-79849918043571078225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082F03AtanDown ^ 2)) * q11EdgeS002G029082F03AtanH5) = N3.frac (-79849918043571078225) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-79849918043571078225 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830417851722665417906471 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082F03AtanDown ^ 2)) * q11EdgeS002G029082F03AtanH5)) = N3.frac (830417851722665417906471) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830417851722665417906471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830417851722665417906471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082F03AtanDown ^ 2)) * q11EdgeS002G029082F03AtanH5)) = q11EdgeS002G029082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082F03AtanDown ^ 2) 4 1 q11EdgeS002G029082F03AtanH5 q11EdgeS002G029082F03AtanH4 q11EdgeS002G029082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e5f067a0ab91c407 : q11EdgeS002G029082F03AtanH3 = N3.frac (62747324969971811171590495430373410206871645031) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G029082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F03AtanH3_exact : hsum (-q11EdgeS002G029082F03AtanDown ^ 2) 3 3 = q11EdgeS002G029082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G029082F03AtanDown = N3.frac (8935878135) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8935878135 : Int) * (8935878135 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (79849918043571078225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanDown) = N3.frac (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F03AtanDown ^ 2) = (q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanDown) := pow_two q11EdgeS002G029082F03AtanDown
  have hBridge8 : (q11EdgeS002G029082F03AtanDown ^ 2) = N3.frac (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F03AtanDown ^ 2)) = N3.frac (-79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F03AtanH3 = N3.frac (62747324969971811171590495430373410206871645031) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e5f067a0ab91c407
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082F03AtanH4 = N3.frac (830417851722665417906471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1dc8a7f60f13edfe
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-79849918043571078225 : Int) * (830417851722665417906471 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-7367644155774799282012460772053684852743775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082F03AtanDown ^ 2)) * q11EdgeS002G029082F03AtanH4) = N3.frac (-7367644155774799282012460772053684852743775) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-7367644155774799282012460772053684852743775 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62747324969971811171590495430373410206871645031 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082F03AtanDown ^ 2)) * q11EdgeS002G029082F03AtanH4)) = N3.frac (62747324969971811171590495430373410206871645031) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62747324969971811171590495430373410206871645031 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62747324969971811171590495430373410206871645031 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082F03AtanDown ^ 2)) * q11EdgeS002G029082F03AtanH4)) = q11EdgeS002G029082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082F03AtanDown ^ 2) 3 2 q11EdgeS002G029082F03AtanH4 q11EdgeS002G029082F03AtanH3 q11EdgeS002G029082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8250e29d92cd10bf : q11EdgeS002G029082F03AtanH2 = N3.frac (33189602450148060376084566974456700040478650084623314920038747159284237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G029082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F03AtanH2_exact : hsum (-q11EdgeS002G029082F03AtanDown ^ 2) 2 4 = q11EdgeS002G029082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G029082F03AtanDown = N3.frac (8935878135) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8935878135 : Int) * (8935878135 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (79849918043571078225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanDown) = N3.frac (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F03AtanDown ^ 2) = (q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanDown) := pow_two q11EdgeS002G029082F03AtanDown
  have hBridge8 : (q11EdgeS002G029082F03AtanDown ^ 2) = N3.frac (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F03AtanDown ^ 2)) = N3.frac (-79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F03AtanH2 = N3.frac (33189602450148060376084566974456700040478650084623314920038747159284237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8250e29d92cd10bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082F03AtanH3 = N3.frac (62747324969971811171590495430373410206871645031) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e5f067a0ab91c407
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-79849918043571078225 : Int) * (62747324969971811171590495430373410206871645031 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-5010368756305570189039122550296989888462368789334075336180133549975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082F03AtanDown ^ 2)) * q11EdgeS002G029082F03AtanH3) = N3.frac (-5010368756305570189039122550296989888462368789334075336180133549975) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-5010368756305570189039122550296989888462368789334075336180133549975 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33189602450148060376084566974456700040478650084623314920038747159284237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082F03AtanDown ^ 2)) * q11EdgeS002G029082F03AtanH3)) = N3.frac (33189602450148060376084566974456700040478650084623314920038747159284237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33189602450148060376084566974456700040478650084623314920038747159284237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33189602450148060376084566974456700040478650084623314920038747159284237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082F03AtanDown ^ 2)) * q11EdgeS002G029082F03AtanH3)) = q11EdgeS002G029082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082F03AtanDown ^ 2) 2 3 q11EdgeS002G029082F03AtanH3 q11EdgeS002G029082F03AtanH2 q11EdgeS002G029082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_815aacbc7968e3bf : q11EdgeS002G029082F03AtanH1 = N3.frac (2508038210622761041198624215339081326907623788189825308371805356099678923027040380402743703637) (((231 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G029082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F03AtanH1_exact : hsum (-q11EdgeS002G029082F03AtanDown ^ 2) 1 5 = q11EdgeS002G029082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G029082F03AtanDown = N3.frac (8935878135) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8935878135 : Int) * (8935878135 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (79849918043571078225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanDown) = N3.frac (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F03AtanDown ^ 2) = (q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanDown) := pow_two q11EdgeS002G029082F03AtanDown
  have hBridge8 : (q11EdgeS002G029082F03AtanDown ^ 2) = N3.frac (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F03AtanDown ^ 2)) = N3.frac (-79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F03AtanH1 = N3.frac (2508038210622761041198624215339081326907623788189825308371805356099678923027040380402743703637) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_815aacbc7968e3bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082F03AtanH2 = N3.frac (33189602450148060376084566974456700040478650084623314920038747159284237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8250e29d92cd10bf
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-79849918043571078225 : Int) * (33189602450148060376084566974456700040478650084623314920038747159284237 : Int) * (((77 * 2 ^ 304 : Nat) : Int) : Int) = (-530037407108605694700290927090855835928424268869384137306559168306279427130147205067287865 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082F03AtanDown ^ 2)) * q11EdgeS002G029082F03AtanH2) = N3.frac (-530037407108605694700290927090855835928424268869384137306559168306279427130147205067287865) (((77 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 304 : Nat) : Int) + (-530037407108605694700290927090855835928424268869384137306559168306279427130147205067287865 : Int) * 3) * (((231 * 2 ^ 304 : Nat) : Int) : Int) = (2508038210622761041198624215339081326907623788189825308371805356099678923027040380402743703637 : Int) * 3 * ((77 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082F03AtanDown ^ 2)) * q11EdgeS002G029082F03AtanH2)) = N3.frac (2508038210622761041198624215339081326907623788189825308371805356099678923027040380402743703637) (((231 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (2508038210622761041198624215339081326907623788189825308371805356099678923027040380402743703637 : Int) * ((231 * 2 ^ 304 : Nat) : Int) = (2508038210622761041198624215339081326907623788189825308371805356099678923027040380402743703637 : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082F03AtanDown ^ 2)) * q11EdgeS002G029082F03AtanH2)) = q11EdgeS002G029082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082F03AtanDown ^ 2) 1 4 q11EdgeS002G029082F03AtanH2 q11EdgeS002G029082F03AtanH1 q11EdgeS002G029082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a1b1f1793087cefa : q11EdgeS002G029082F03AtanH0 = N3.frac (189555399271625640500046334444408078873746970802296250158590527647646978411868615874961008744328592369821299222016777) (((77 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G029082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F03AtanH0_exact : hsum (-q11EdgeS002G029082F03AtanDown ^ 2) 0 6 = q11EdgeS002G029082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G029082F03AtanDown = N3.frac (8935878135) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8935878135 : Int) * (8935878135 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (79849918043571078225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanDown) = N3.frac (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F03AtanDown ^ 2) = (q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanDown) := pow_two q11EdgeS002G029082F03AtanDown
  have hBridge8 : (q11EdgeS002G029082F03AtanDown ^ 2) = N3.frac (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F03AtanDown ^ 2)) = N3.frac (-79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F03AtanH0 = N3.frac (189555399271625640500046334444408078873746970802296250158590527647646978411868615874961008744328592369821299222016777) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a1b1f1793087cefa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082F03AtanH1 = N3.frac (2508038210622761041198624215339081326907623788189825308371805356099678923027040380402743703637) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_815aacbc7968e3bf
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-79849918043571078225 : Int) * (2508038210622761041198624215339081326907623788189825308371805356099678923027040380402743703637 : Int) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (-66755548522790709046546037533062563199274436818711930910634360285557613461710192470147607305064151560597981334775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082F03AtanDown ^ 2)) * q11EdgeS002G029082F03AtanH1) = N3.frac (-66755548522790709046546037533062563199274436818711930910634360285557613461710192470147607305064151560597981334775) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 380 : Nat) : Int) + (-66755548522790709046546037533062563199274436818711930910634360285557613461710192470147607305064151560597981334775 : Int) * 1) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (189555399271625640500046334444408078873746970802296250158590527647646978411868615874961008744328592369821299222016777 : Int) * 1 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082F03AtanDown ^ 2)) * q11EdgeS002G029082F03AtanH1)) = N3.frac (189555399271625640500046334444408078873746970802296250158590527647646978411868615874961008744328592369821299222016777) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (189555399271625640500046334444408078873746970802296250158590527647646978411868615874961008744328592369821299222016777 : Int) * ((77 * 2 ^ 380 : Nat) : Int) = (189555399271625640500046334444408078873746970802296250158590527647646978411868615874961008744328592369821299222016777 : Int) * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082F03AtanDown ^ 2)) * q11EdgeS002G029082F03AtanH1)) = q11EdgeS002G029082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082F03AtanDown ^ 2) 0 5 q11EdgeS002G029082F03AtanH1 q11EdgeS002G029082F03AtanH0 q11EdgeS002G029082F03AtanH1_exact hBridge33
theorem q11EdgeS002G029082F03AtanP0_exact : (q11EdgeS002G029082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G029082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G029082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_37ab9de37afcbd71 : q11EdgeS002G029082F03AtanP1 = N3.frac (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G029082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F03AtanP1_exact : (q11EdgeS002G029082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G029082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G029082F03AtanP1 = N3.frac (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_37ab9de37afcbd71
  have hBridge2 : q11EdgeS002G029082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082F03AtanDown = N3.frac (8935878135) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8935878135 : Int) * (8935878135 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (79849918043571078225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanDown) = N3.frac (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F03AtanDown ^ 2) = (q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanDown) := pow_two q11EdgeS002G029082F03AtanDown
  have hBridge10 : (q11EdgeS002G029082F03AtanDown ^ 2) = N3.frac (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (79849918043571078225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (79849918043571078225 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F03AtanP0 * (q11EdgeS002G029082F03AtanDown ^ 2)) = N3.frac (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79849918043571078225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (79849918043571078225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082F03AtanP0 * (q11EdgeS002G029082F03AtanDown ^ 2)) = q11EdgeS002G029082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F03AtanDown ^ 2) 0 q11EdgeS002G029082F03AtanP0 q11EdgeS002G029082F03AtanP1 q11EdgeS002G029082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_11d57531f5770a34 : q11EdgeS002G029082F03AtanP2 = N3.frac (6376009411565018048774109957689069150625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G029082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F03AtanP2_exact : (q11EdgeS002G029082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G029082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G029082F03AtanP2 = N3.frac (6376009411565018048774109957689069150625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_11d57531f5770a34
  have hBridge2 : q11EdgeS002G029082F03AtanP1 = N3.frac (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_37ab9de37afcbd71
  have hBridge3 : q11EdgeS002G029082F03AtanDown = N3.frac (8935878135) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8935878135 : Int) * (8935878135 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (79849918043571078225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanDown) = N3.frac (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F03AtanDown ^ 2) = (q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanDown) := pow_two q11EdgeS002G029082F03AtanDown
  have hBridge10 : (q11EdgeS002G029082F03AtanDown ^ 2) = N3.frac (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79849918043571078225 : Int) * (79849918043571078225 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (6376009411565018048774109957689069150625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F03AtanP1 * (q11EdgeS002G029082F03AtanDown ^ 2)) = N3.frac (6376009411565018048774109957689069150625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6376009411565018048774109957689069150625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (6376009411565018048774109957689069150625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082F03AtanP1 * (q11EdgeS002G029082F03AtanDown ^ 2)) = q11EdgeS002G029082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F03AtanDown ^ 2) 1 q11EdgeS002G029082F03AtanP1 q11EdgeS002G029082F03AtanP2 q11EdgeS002G029082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_73f42a494eec5682 : q11EdgeS002G029082F03AtanP3 = N3.frac (509123828958504547697768301721129251494957770939316182640625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G029082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F03AtanP3_exact : (q11EdgeS002G029082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G029082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G029082F03AtanP3 = N3.frac (509123828958504547697768301721129251494957770939316182640625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_73f42a494eec5682
  have hBridge2 : q11EdgeS002G029082F03AtanP2 = N3.frac (6376009411565018048774109957689069150625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_11d57531f5770a34
  have hBridge3 : q11EdgeS002G029082F03AtanDown = N3.frac (8935878135) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8935878135 : Int) * (8935878135 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (79849918043571078225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanDown) = N3.frac (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F03AtanDown ^ 2) = (q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanDown) := pow_two q11EdgeS002G029082F03AtanDown
  have hBridge10 : (q11EdgeS002G029082F03AtanDown ^ 2) = N3.frac (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6376009411565018048774109957689069150625 : Int) * (79849918043571078225 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (509123828958504547697768301721129251494957770939316182640625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F03AtanP2 * (q11EdgeS002G029082F03AtanDown ^ 2)) = N3.frac (509123828958504547697768301721129251494957770939316182640625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (509123828958504547697768301721129251494957770939316182640625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (509123828958504547697768301721129251494957770939316182640625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082F03AtanP2 * (q11EdgeS002G029082F03AtanDown ^ 2)) = q11EdgeS002G029082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F03AtanDown ^ 2) 2 q11EdgeS002G029082F03AtanP2 q11EdgeS002G029082F03AtanP3 q11EdgeS002G029082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9821aed48ca4db35 : q11EdgeS002G029082F03AtanP4 = N3.frac (40653496016365687714056409602189135931490480175189683390595506840593058937890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G029082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F03AtanP4_exact : (q11EdgeS002G029082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G029082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G029082F03AtanP4 = N3.frac (40653496016365687714056409602189135931490480175189683390595506840593058937890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9821aed48ca4db35
  have hBridge2 : q11EdgeS002G029082F03AtanP3 = N3.frac (509123828958504547697768301721129251494957770939316182640625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_73f42a494eec5682
  have hBridge3 : q11EdgeS002G029082F03AtanDown = N3.frac (8935878135) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8935878135 : Int) * (8935878135 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (79849918043571078225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanDown) = N3.frac (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F03AtanDown ^ 2) = (q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanDown) := pow_two q11EdgeS002G029082F03AtanDown
  have hBridge10 : (q11EdgeS002G029082F03AtanDown ^ 2) = N3.frac (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (509123828958504547697768301721129251494957770939316182640625 : Int) * (79849918043571078225 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (40653496016365687714056409602189135931490480175189683390595506840593058937890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F03AtanP3 * (q11EdgeS002G029082F03AtanDown ^ 2)) = N3.frac (40653496016365687714056409602189135931490480175189683390595506840593058937890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40653496016365687714056409602189135931490480175189683390595506840593058937890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (40653496016365687714056409602189135931490480175189683390595506840593058937890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082F03AtanP3 * (q11EdgeS002G029082F03AtanDown ^ 2)) = q11EdgeS002G029082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F03AtanDown ^ 2) 3 q11EdgeS002G029082F03AtanP3 q11EdgeS002G029082F03AtanP4 q11EdgeS002G029082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2feb4aa12f8955d2 : q11EdgeS002G029082F03AtanP5 = N3.frac (3246178325091443477029807013704288379459992432685651805741014591614414885444736275593617838369140625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G029082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F03AtanP5_exact : (q11EdgeS002G029082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G029082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G029082F03AtanP5 = N3.frac (3246178325091443477029807013704288379459992432685651805741014591614414885444736275593617838369140625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2feb4aa12f8955d2
  have hBridge2 : q11EdgeS002G029082F03AtanP4 = N3.frac (40653496016365687714056409602189135931490480175189683390595506840593058937890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9821aed48ca4db35
  have hBridge3 : q11EdgeS002G029082F03AtanDown = N3.frac (8935878135) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8935878135 : Int) * (8935878135 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (79849918043571078225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanDown) = N3.frac (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F03AtanDown ^ 2) = (q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanDown) := pow_two q11EdgeS002G029082F03AtanDown
  have hBridge10 : (q11EdgeS002G029082F03AtanDown ^ 2) = N3.frac (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40653496016365687714056409602189135931490480175189683390595506840593058937890625 : Int) * (79849918043571078225 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (3246178325091443477029807013704288379459992432685651805741014591614414885444736275593617838369140625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F03AtanP4 * (q11EdgeS002G029082F03AtanDown ^ 2)) = N3.frac (3246178325091443477029807013704288379459992432685651805741014591614414885444736275593617838369140625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3246178325091443477029807013704288379459992432685651805741014591614414885444736275593617838369140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (3246178325091443477029807013704288379459992432685651805741014591614414885444736275593617838369140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082F03AtanP4 * (q11EdgeS002G029082F03AtanDown ^ 2)) = q11EdgeS002G029082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F03AtanDown ^ 2) 4 q11EdgeS002G029082F03AtanP4 q11EdgeS002G029082F03AtanP5 q11EdgeS002G029082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b01efe3f9bf3128a : q11EdgeS002G029082F03AtanP6 = N3.frac (259207073213368593877323737615944015398996476029979630007426526040268767082839685149092803895497813783055982597900390625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G029082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F03AtanP6_exact : (q11EdgeS002G029082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G029082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G029082F03AtanP6 = N3.frac (259207073213368593877323737615944015398996476029979630007426526040268767082839685149092803895497813783055982597900390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b01efe3f9bf3128a
  have hBridge2 : q11EdgeS002G029082F03AtanP5 = N3.frac (3246178325091443477029807013704288379459992432685651805741014591614414885444736275593617838369140625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2feb4aa12f8955d2
  have hBridge3 : q11EdgeS002G029082F03AtanDown = N3.frac (8935878135) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8935878135 : Int) * (8935878135 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (79849918043571078225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanDown) = N3.frac (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F03AtanDown ^ 2) = (q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanDown) := pow_two q11EdgeS002G029082F03AtanDown
  have hBridge10 : (q11EdgeS002G029082F03AtanDown ^ 2) = N3.frac (79849918043571078225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3246178325091443477029807013704288379459992432685651805741014591614414885444736275593617838369140625 : Int) * (79849918043571078225 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (259207073213368593877323737615944015398996476029979630007426526040268767082839685149092803895497813783055982597900390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F03AtanP5 * (q11EdgeS002G029082F03AtanDown ^ 2)) = N3.frac (259207073213368593877323737615944015398996476029979630007426526040268767082839685149092803895497813783055982597900390625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (259207073213368593877323737615944015398996476029979630007426526040268767082839685149092803895497813783055982597900390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (259207073213368593877323737615944015398996476029979630007426526040268767082839685149092803895497813783055982597900390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082F03AtanP5 * (q11EdgeS002G029082F03AtanDown ^ 2)) = q11EdgeS002G029082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F03AtanDown ^ 2) 5 q11EdgeS002G029082F03AtanP5 q11EdgeS002G029082F03AtanP6 q11EdgeS002G029082F03AtanP5_exact hBridge19
def q11EdgeS002G029082F03AtanSeries : QI := ⟨((1663781992274772433541084483410744853492973150760609384366515138341889981437229180083102611985920719316732404883848672936231222649399667733725169310485 : Rat) / (1001 * 2 ^ 494)), ((1663781992321336629931059637213458163511017370378374902304138852864908742920465553012785190561928873729704594565939110945559043682671492466520797226219 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS002G029082F03AtanShifted : QI := ⟨((1663781992274772433541084483410744853492973150760609384366515138341889981437229180083102611985920719316732404883848672936231222649399667733725169310485 : Rat) / (1001 * 2 ^ 494)), ((1663781992321336629931059637213458163511017370378374902304138852864908742920465553012785190561928873729704594565939110945559043682671492466520797226219 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS002G029082F03AtanPositive : QI := ⟨((7510914989534997933623798506904947262948837482685166791420575756843726978111137142890335391898304831932823493335930052882402542855713998468963895366411696587497962757 : Rat) / (95462799072265625 * 2 ^ 494)), ((7510914989539438641464333148999162778056604534870939339894726967583814517078107290328415754396871218080592269382779748235816912081495908498464696565518765949053403899 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS002G029082F03AtanValue : QI := ⟨((1691377896965 : Rat) / 1099511627776), ((1691377896967 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8f74c49ade8897c4 : q11EdgeS002G029082F03AtanSeries.lo = N3.frac (1663781992274772433541084483410744853492973150760609384366515138341889981437229180083102611985920719316732404883848672936231222649399667733725169310485) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G029082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cefd45d27e55c828 : q11EdgeS002G029082F03AtanSeries.hi = N3.frac (1663781992321336629931059637213458163511017370378374902304138852864908742920465553012785190561928873729704594565939110945559043682671492466520797226219) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G029082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F03AtanSeries_exact : atser q11EdgeS002G029082F03AtanRatio = q11EdgeS002G029082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G029082F03AtanRatio q11EdgeS002G029082F03AtanDown q11EdgeS002G029082F03AtanUp q11EdgeS002G029082F03AtanH0 q11EdgeS002G029082F03AtanP6 q11EdgeS002G029082F03AtanSeries
    q11EdgeS002G029082F03AtanDown_exact q11EdgeS002G029082F03AtanUp_exact q11EdgeS002G029082F03AtanH0_exact q11EdgeS002G029082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F03AtanDown = N3.frac (8935878135) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G029082F03AtanUp = N3.frac (35743512541) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G029082F03AtanH0 = N3.frac (189555399271625640500046334444408078873746970802296250158590527647646978411868615874961008744328592369821299222016777) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a1b1f1793087cefa
  have hBridge7 : q11EdgeS002G029082F03AtanP6 = N3.frac (259207073213368593877323737615944015398996476029979630007426526040268767082839685149092803895497813783055982597900390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b01efe3f9bf3128a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (8935878135 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8935878135 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G029082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (8935878135 : Int) * (189555399271625640500046334444408078873746970802296250158590527647646978411868615874961008744328592369821299222016777 : Int) * (((77 * 2 ^ 418 : Nat) : Int) : Int) = (1693843947722514486849734506448683525025270981914722469584639378424721618589433789089777972015989673812813981575312228197470895 : Int) * 274877906944 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanH0) = N3.frac (1693843947722514486849734506448683525025270981914722469584639378424721618589433789089777972015989673812813981575312228197470895) (((77 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8935878135 : Int) * (259207073213368593877323737615944015398996476029979630007426526040268767082839685149092803895497813783055982597900390625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2316242817964684607724072059278791154587995911098346580278752581662245805298954876234062601415621739124311588377518597493896484375 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanP6) = N3.frac (2316242817964684607724072059278791154587995911098346580278752581662245805298954876234062601415621739124311588377518597493896484375) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2316242817964684607724072059278791154587995911098346580278752581662245805298954876234062601415621739124311588377518597493896484375 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2316242817964684607724072059278791154587995911098346580278752581662245805298954876234062601415621739124311588377518597493896484375 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanP6) / (13 : Rat)) = N3.frac (2316242817964684607724072059278791154587995911098346580278752581662245805298954876234062601415621739124311588377518597493896484375) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((1693843947722514486849734506448683525025270981914722469584639378424721618589433789089777972015989673812813981575312228197470895 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2316242817964684607724072059278791154587995911098346580278752581662245805298954876234062601415621739124311588377518597493896484375 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (1663781992274772433541084483410744853492973150760609384366515138341889981437229180083102611985920719316732404883848672936231222649399667733725169310485 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanH0) - ((q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanP6) / (13 : Rat))) = N3.frac (1663781992274772433541084483410744853492973150760609384366515138341889981437229180083102611985920719316732404883848672936231222649399667733725169310485) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((1693843947722514486849734506448683525025270981914722469584639378424721618589433789089777972015989673812813981575312228197470895 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2316242817964684607724072059278791154587995911098346580278752581662245805298954876234062601415621739124311588377518597493896484375 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (1663781992274772433897785877377306283082480247889543222173066508651035354800157077659088466001959770256778045501854420761375207259537531747785227904235 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanH0) + ((q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanP6) / (13 : Rat))) = N3.frac (1663781992274772433897785877377306283082480247889543222173066508651035354800157077659088466001959770256778045501854420761375207259537531747785227904235) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((35743512541 : Int) * 274877906944 - (8935878135 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G029082F03AtanUp - q11EdgeS002G029082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((1663781992274772433897785877377306283082480247889543222173066508651035354800157077659088466001959770256778045501854420761375207259537531747785227904235 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 494 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (1663781992321336629931059637213458163511017370378374902304138852864908742920465553012785190561928873729704594565939110945559043682671492466520797226219 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanH0) + ((q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G029082F03AtanUp - q11EdgeS002G029082F03AtanDown)) = N3.frac (1663781992321336629931059637213458163511017370378374902304138852864908742920465553012785190561928873729704594565939110945559043682671492466520797226219) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G029082F03AtanSeries.lo = N3.frac (1663781992274772433541084483410744853492973150760609384366515138341889981437229180083102611985920719316732404883848672936231222649399667733725169310485) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8f74c49ade8897c4
  have hBridge52 : q11EdgeS002G029082F03AtanSeries.hi = N3.frac (1663781992321336629931059637213458163511017370378374902304138852864908742920465553012785190561928873729704594565939110945559043682671492466520797226219) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cefd45d27e55c828
  have hInt53 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (1663781992274772433541084483410744853492973150760609384366515138341889981437229180083102611985920719316732404883848672936231222649399667733725169310485 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (1663781992274772433541084483410744853492973150760609384366515138341889981437229180083102611985920719316732404883848672936231222649399667733725169310485 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanH0) - ((q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanP6) / (13 : Rat))) = q11EdgeS002G029082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (1663781992321336629931059637213458163511017370378374902304138852864908742920465553012785190561928873729704594565939110945559043682671492466520797226219 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (1663781992321336629931059637213458163511017370378374902304138852864908742920465553012785190561928873729704594565939110945559043682671492466520797226219 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanH0) + ((q11EdgeS002G029082F03AtanDown * q11EdgeS002G029082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G029082F03AtanUp - q11EdgeS002G029082F03AtanDown)) = q11EdgeS002G029082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a8128ec42f0c7b8e : q11EdgeS002G029082F03AtanShifted.lo = N3.frac (1663781992274772433541084483410744853492973150760609384366515138341889981437229180083102611985920719316732404883848672936231222649399667733725169310485) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G029082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f86d8bb01bfe8bde : q11EdgeS002G029082F03AtanShifted.hi = N3.frac (1663781992321336629931059637213458163511017370378374902304138852864908742920465553012785190561928873729704594565939110945559043682671492466520797226219) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G029082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F03AtanShifted_exact : atanS q11EdgeS002G029082F03AtanReduced = q11EdgeS002G029082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G029082F03AtanReduced q11EdgeS002G029082F03AtanRatio q11EdgeS002G029082F03AtanIndex q11EdgeS002G029082F03AtanSeries q11EdgeS002G029082F03AtanShifted
    q11EdgeS002G029082F03AtanIndex_exact q11EdgeS002G029082F03AtanRatio_exact q11EdgeS002G029082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F03AtanSeries.lo = N3.frac (1663781992274772433541084483410744853492973150760609384366515138341889981437229180083102611985920719316732404883848672936231222649399667733725169310485) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8f74c49ade8897c4
  have hBridge5 : q11EdgeS002G029082F03AtanSeries.hi = N3.frac (1663781992321336629931059637213458163511017370378374902304138852864908742920465553012785190561928873729704594565939110945559043682671492466520797226219) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cefd45d27e55c828
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (1663781992274772433541084483410744853492973150760609384366515138341889981437229180083102611985920719316732404883848672936231222649399667733725169310485 : Int) * 1) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (1663781992274772433541084483410744853492973150760609384366515138341889981437229180083102611985920719316732404883848672936231222649399667733725169310485 : Int) * 1 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G029082F03AtanSeries.lo) = N3.frac (1663781992274772433541084483410744853492973150760609384366515138341889981437229180083102611985920719316732404883848672936231222649399667733725169310485) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (1663781992321336629931059637213458163511017370378374902304138852864908742920465553012785190561928873729704594565939110945559043682671492466520797226219 : Int) * 1) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (1663781992321336629931059637213458163511017370378374902304138852864908742920465553012785190561928873729704594565939110945559043682671492466520797226219 : Int) * 1 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G029082F03AtanSeries.hi) = N3.frac (1663781992321336629931059637213458163511017370378374902304138852864908742920465553012785190561928873729704594565939110945559043682671492466520797226219) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G029082F03AtanShifted.lo = N3.frac (1663781992274772433541084483410744853492973150760609384366515138341889981437229180083102611985920719316732404883848672936231222649399667733725169310485) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a8128ec42f0c7b8e
  have hBridge17 : q11EdgeS002G029082F03AtanShifted.hi = N3.frac (1663781992321336629931059637213458163511017370378374902304138852864908742920465553012785190561928873729704594565939110945559043682671492466520797226219) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f86d8bb01bfe8bde
  have hInt18 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (1663781992274772433541084483410744853492973150760609384366515138341889981437229180083102611985920719316732404883848672936231222649399667733725169310485 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (1663781992274772433541084483410744853492973150760609384366515138341889981437229180083102611985920719316732404883848672936231222649399667733725169310485 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G029082F03AtanSeries.lo) = q11EdgeS002G029082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (1663781992321336629931059637213458163511017370378374902304138852864908742920465553012785190561928873729704594565939110945559043682671492466520797226219 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (1663781992321336629931059637213458163511017370378374902304138852864908742920465553012785190561928873729704594565939110945559043682671492466520797226219 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G029082F03AtanSeries.hi) = q11EdgeS002G029082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G029082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5ec662a782177688 : q11EdgeS002G029082F03AtanPositive.lo = N3.frac (7510914989534997933623798506904947262948837482685166791420575756843726978111137142890335391898304831932823493335930052882402542855713998468963895366411696587497962757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G029082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b6142df28ca749e7 : q11EdgeS002G029082F03AtanPositive.hi = N3.frac (7510914989539438641464333148999162778056604534870939339894726967583814517078107290328415754396871218080592269382779748235816912081495908498464696565518765949053403899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G029082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F03AtanPositive_exact : atanP q11EdgeS002G029082F03AtanMagnitude = q11EdgeS002G029082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G029082F03AtanMagnitude q11EdgeS002G029082F03AtanReduced q11EdgeS002G029082F03AtanShifted q11EdgeS002G029082F03AtanPositive
    q11EdgeS002G029082F03AtanReduced_exact q11EdgeS002G029082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F03AtanMagnitude = N3.frac (115823038153082498661) (3765237321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt7 : (1 : Int) * 3765237321875000000 < (115823038153082498661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112057800831207498660 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G029082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G029082F03AtanShifted.lo = N3.frac (1663781992274772433541084483410744853492973150760609384366515138341889981437229180083102611985920719316732404883848672936231222649399667733725169310485) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a8128ec42f0c7b8e
  have hBridge24 : q11EdgeS002G029082F03AtanShifted.hi = N3.frac (1663781992321336629931059637213458163511017370378374902304138852864908742920465553012785190561928873729704594565939110945559043682671492466520797226219) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f86d8bb01bfe8bde
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) - (1663781992321336629931059637213458163511017370378374902304138852864908742920465553012785190561928873729704594565939110945559043682671492466520797226219 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7510914989534997933623798506904947262948837482685166791420575756843726978111137142890335391898304831932823493335930052882402542855713998468963895366411696587497962757 : Int) * 100000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082F03AtanShifted.hi) = N3.frac (7510914989534997933623798506904947262948837482685166791420575756843726978111137142890335391898304831932823493335930052882402542855713998468963895366411696587497962757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) - (1663781992274772433541084483410744853492973150760609384366515138341889981437229180083102611985920719316732404883848672936231222649399667733725169310485 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7510914989539438641464333148999162778056604534870939339894726967583814517078107290328415754396871218080592269382779748235816912081495908498464696565518765949053403899 : Int) * 200000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082F03AtanShifted.lo) = N3.frac (7510914989539438641464333148999162778056604534870939339894726967583814517078107290328415754396871218080592269382779748235816912081495908498464696565518765949053403899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G029082F03AtanPositive.lo = N3.frac (7510914989534997933623798506904947262948837482685166791420575756843726978111137142890335391898304831932823493335930052882402542855713998468963895366411696587497962757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5ec662a782177688
  have hBridge46 : q11EdgeS002G029082F03AtanPositive.hi = N3.frac (7510914989539438641464333148999162778056604534870939339894726967583814517078107290328415754396871218080592269382779748235816912081495908498464696565518765949053403899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b6142df28ca749e7
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7510914989534997933623798506904947262948837482685166791420575756843726978111137142890335391898304831932823493335930052882402542855713998468963895366411696587497962757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7510914989534997933623798506904947262948837482685166791420575756843726978111137142890335391898304831932823493335930052882402542855713998468963895366411696587497962757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082F03AtanShifted.hi) = q11EdgeS002G029082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7510914989539438641464333148999162778056604534870939339894726967583814517078107290328415754396871218080592269382779748235816912081495908498464696565518765949053403899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7510914989539438641464333148999162778056604534870939339894726967583814517078107290328415754396871218080592269382779748235816912081495908498464696565518765949053403899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082F03AtanShifted.lo) = q11EdgeS002G029082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G029082F03AtanValue_exact : atanI q11EdgeS002G029082F03AtanArgument = q11EdgeS002G029082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G029082F03AtanArgument q11EdgeS002G029082F03AtanMagnitude q11EdgeS002G029082F03AtanPositive q11EdgeS002G029082F03AtanValue
    q11EdgeS002G029082F03AtanMagnitude_exact q11EdgeS002G029082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F03AtanArgument = N3.frac (115823038153082498661) (3765237321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt7 : (0 : Int) * 3765237321875000000 ≤ (115823038153082498661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115823038153082498661 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G029082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082F03AtanPositive.lo = N3.frac (7510914989534997933623798506904947262948837482685166791420575756843726978111137142890335391898304831932823493335930052882402542855713998468963895366411696587497962757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5ec662a782177688
  have hBridge10 : q11EdgeS002G029082F03AtanPositive.hi = N3.frac (7510914989539438641464333148999162778056604534870939339894726967583814517078107290328415754396871218080592269382779748235816912081495908498464696565518765949053403899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b6142df28ca749e7
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1691377896965 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7510914989534997933623798506904947262948837482685166791420575756843726978111137142890335391898304831932823493335930052882402542855713998468963895366411696587497962757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4396978713241157287475528895893946496985064073850684427480874058780443440248885769570563345504899128751675880903271550690997339596153851608575415085709442032894738432 rfl
  have hInt13 : (7510914989534997933623798506904947262948837482685166791420575756843726978111137142890335391898304831932823493335930052882402542855713998468963895366411696587497962757 : Int) * 1099511627776 < ((1691377896965 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 485631128737449311919750521329427678099852708661247013159776123383614544998903895648852918817843782390490928553803495431414259864732982128294063314290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS002G029082F03AtanPositive.lo) = N3.frac (1691377896965) 1099511627776 := root129_rdn_cert (1691377896965 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1691377896967 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7510914989539438641464333148999162778056604534870939339894726967583814517078107290328415754396871218080592269382779748235816912081495908498464696565518765949053403899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4396978777486440851208720048565843931300060812248615767635087502923561763443551643850020780913181239348416046288533211436334503046073124998092448118469607343075098623 rfl
  have hInt17 : (7510914989539438641464333148999162778056604534870939339894726967583814517078107290328415754396871218080592269382779748235816912081495908498464696565518765949053403899 : Int) * 1099511627776 ≤ (1691377896967 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 485631064492165748186559368657530243784855970263315673005562679240496221804238021369395483409561671793750763168541834686077096414813708738777030281530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS002G029082F03AtanPositive.hi) = N3.frac (1691377896967) 1099511627776 := root129_rup_cert (1691377896967 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G029082F03AtanValue.lo = N3.frac (1691377896965) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G029082F03AtanValue.hi = N3.frac (1691377896967) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1691377896965 : Int) * 1099511627776 = (1691377896965 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G029082F03AtanPositive.lo) = q11EdgeS002G029082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1691377896967 : Int) * 1099511627776 = (1691377896967 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G029082F03AtanPositive.hi) = q11EdgeS002G029082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G029082F03 : EV := ⟨⟨((2665894440109 : Rat) / 549755813888), ((5331788880225 : Rat) / 1099511627776)⟩, ⟨((3899998544151 : Rat) / 2199023255552), ((3899998544153 : Rat) / 2199023255552)⟩, ⟨((1691377896965 : Rat) / 1099511627776), ((1691377896967 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G029082F03AtU_exact : edge q11EdgeS002G029082F03U q11EdgeS002G029082Y = q11EdgeS002G029082F03 := by
  refine q11Edge082_exact q11EdgeS002G029082F03U q11EdgeS002G029082Y q11EdgeS002G029082F03LogArgument q11EdgeS002G029082F03AtanArgument q11EdgeS002G029082F03LogValue q11EdgeS002G029082F03AtanValue q11EdgeS002G029082F03
    q11EdgeS002G029082F03LogArgument_exact q11EdgeS002G029082F03AtanArgument_exact q11EdgeS002G029082F03LogValue_exact q11EdgeS002G029082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F03U = N3.frac (115823038153082498661) (19669665174960445000) := rfl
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
  have hInt18 : (0 : Int) * 19669665174960445000 ≤ (115823038153082498661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115823038153082498661 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G029082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3933933034992089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3933933034992088 rfl
  have hInt22 : (0 : Int) * 3933933034992089 ≤ (753047464375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 753047464375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G029082F03LogValue.lo = N3.frac (3899998544151) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G029082F03LogValue.hi = N3.frac (3899998544153) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3899998544151 : Int) * (2199023255552 : Int) = (3899998544151 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F03LogValue.lo) = N3.frac (3899998544151) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3899998544153 : Int) * (2199023255552 : Int) = (3899998544153 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F03LogValue.hi) = N3.frac (3899998544153) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G029082F03AtanValue.lo = N3.frac (1691377896965) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G029082F03AtanValue.hi = N3.frac (1691377896967) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3899998544151 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1700975288599 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F03LogValue.lo) - (1 : Rat)) = N3.frac (1700975288599) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43254051148659317436726640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (115823038153082498661 : Int) * (1700975288599 : Int) * (43254051148659317436726640640000 : Int) = (197012125748852491101350506065939 : Int) * 19669665174960445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F03LogValue.lo) - (1 : Rat))) = N3.frac (197012125748852491101350506065939) (43254051148659317436726640640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (540675639358241467959083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (753047464375000 : Int) * (1691377896965 : Int) * (540675639358241467959083008 : Int) = (159210979576176657265234375 : Int) * 3933933034992089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G029082Y * q11EdgeS002G029082F03AtanValue.lo) = N3.frac (159210979576176657265234375) (540675639358241467959083008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43254051148659317436726640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (540675639358241467959083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43254051148659317436726640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((197012125748852491101350506065939 : Int) * 540675639358241467959083008 + (159210979576176657265234375 : Int) * 43254051148659317436726640640000) * (43254051148659317436726640640000 : Int) = (209749004114946623682569256065939 : Int) * 43254051148659317436726640640000 * 540675639358241467959083008 := rfl
  have hBridge57 : ((q11EdgeS002G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082F03AtanValue.lo)) = N3.frac (209749004114946623682569256065939) (43254051148659317436726640640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3899998544153 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1700975288601 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F03LogValue.hi) - (1 : Rat)) = N3.frac (1700975288601) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43254051148659317436726640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (115823038153082498661 : Int) * (1700975288601 : Int) * (43254051148659317436726640640000 : Int) = (197012125749084137177656671063261 : Int) * 19669665174960445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F03LogValue.hi) - (1 : Rat))) = N3.frac (197012125749084137177656671063261) (43254051148659317436726640640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (540675639358241467959083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (753047464375000 : Int) * (1691377896967 : Int) * (540675639358241467959083008 : Int) = (159210979576364919131328125 : Int) * 3933933034992089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G029082Y * q11EdgeS002G029082F03AtanValue.hi) = N3.frac (159210979576364919131328125) (540675639358241467959083008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43254051148659317436726640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (540675639358241467959083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43254051148659317436726640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((197012125749084137177656671063261 : Int) * 540675639358241467959083008 + (159210979576364919131328125 : Int) * 43254051148659317436726640640000) * (43254051148659317436726640640000 : Int) = (209749004115193330708162921063261 : Int) * 43254051148659317436726640640000 * 540675639358241467959083008 := rfl
  have hBridge77 : ((q11EdgeS002G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082F03AtanValue.hi)) = N3.frac (209749004115193330708162921063261) (43254051148659317436726640640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43254051148659317436726640640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5331788880218 : Int) * 43254051148659317436726640640000 ≤ (209749004114946623682569256065939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17525648640096889599461020401664 rfl
  have hInt80 : (209749004114946623682569256065939 : Int) * 1099511627776 < ((5331788880218 : Int)+1) * 43254051148659317436726640640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25728402508562427837265620238335 rfl
  have hBridge81 : (rdn ((q11EdgeS002G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082F03AtanValue.lo))) = N3.frac (5331788880218) 1099511627776 := root129_rdn_cert (5331788880218 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43254051148659317436726640640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5331788880225 : Int)-1) * 43254051148659317436726640640000 < (209749004115193330708162921063261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29258585042406878938248077377535 rfl
  have hInt84 : (209749004115193330708162921063261 : Int) * 1099511627776 ≤ (5331788880225 : Int) * 43254051148659317436726640640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13995466106252438498478563262464 rfl
  have hBridge85 : (rup ((q11EdgeS002G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082F03AtanValue.hi))) = N3.frac (5331788880225) 1099511627776 := root129_rup_cert (5331788880225 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G029082F03.g.lo = N3.frac (2665894440109) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5331788880218 : Int) * 549755813888 = (2665894440109 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082F03AtanValue.lo))) = q11EdgeS002G029082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G029082F03.g.hi = N3.frac (5331788880225) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5331788880225 : Int) * 1099511627776 = (5331788880225 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082F03AtanValue.hi))) = q11EdgeS002G029082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G029082F03.l.lo = N3.frac (3899998544151) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3899998544151 : Int) * 2199023255552 = (3899998544151 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F03LogValue.lo) = q11EdgeS002G029082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G029082F03.l.hi = N3.frac (3899998544153) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3899998544153 : Int) * 2199023255552 = (3899998544153 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F03LogValue.hi) = q11EdgeS002G029082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G029082F03.a.lo = N3.frac (1691377896965) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1691377896965 : Int) * 1099511627776 = (1691377896965 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G029082F03AtanValue.lo = q11EdgeS002G029082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G029082F03.a.hi = N3.frac (1691377896967) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1691377896967 : Int) * 1099511627776 = (1691377896967 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G029082F03AtanValue.hi = q11EdgeS002G029082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G029082F03_exact : edge (q11EdgeS002G029082X + frequencyEdge 3) q11EdgeS002G029082Y = q11EdgeS002G029082F03 := by
  rw [q11EdgeS002G029082F03U_exact]
  exact q11EdgeS002G029082F03AtU_exact

end Li2Lean.P0.Q11Data
end
