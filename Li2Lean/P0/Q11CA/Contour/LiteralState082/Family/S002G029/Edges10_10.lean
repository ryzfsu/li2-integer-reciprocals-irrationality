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
def q11EdgeS002G029082F01U : Rat := ((76483707803161608661 : Rat) / 19669665174960445000)
def q11EdgeS002G029082F01LogArgument : Rat := ((5863934571409444368375257905925310212921 : Rat) / 386895728095051713413007314598025000000)
def q11EdgeS002G029082F01AtanArgument : Rat := ((76483707803161608661 : Rat) / 3765237321875000000)
theorem q11EdgeS002G029082F01U_exact : q11EdgeS002G029082X + frequencyEdge 1 = q11EdgeS002G029082F01U := by
  have hBridge1 : q11EdgeS002G029082X = N3.frac (46979210040720941161) (19669665174960445000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46979210040720941161 : Int) * 2 + (3 : Int) * 19669665174960445000) * (19669665174960445000 : Int) = (76483707803161608661 : Int) * 19669665174960445000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G029082X + frequencyEdge 1) = N3.frac (76483707803161608661) (19669665174960445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G029082F01U = N3.frac (76483707803161608661) (19669665174960445000) := rfl
  have hInt9 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (76483707803161608661 : Int) * 19669665174960445000 = (76483707803161608661 : Int) * 19669665174960445000 := rfl
  have hBridge12 : (q11EdgeS002G029082X + frequencyEdge 1) = q11EdgeS002G029082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G029082F01LogArgument_exact : q11EdgeS002G029082F01U ^ 2 + q11EdgeS002G029082Y ^ 2 = q11EdgeS002G029082F01LogArgument := by
  have hBridge1 : q11EdgeS002G029082F01U = N3.frac (76483707803161608661) (19669665174960445000) := rfl
  have hInt2 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (76483707803161608661 : Int) * (76483707803161608661 : Int) * (386895728095051713413007314598025000000 : Int) = (5849757559319403946021742280925310212921 : Int) * 19669665174960445000 * 19669665174960445000 := rfl
  have hBridge6 : (q11EdgeS002G029082F01U * q11EdgeS002G029082F01U) = N3.frac (5849757559319403946021742280925310212921) (386895728095051713413007314598025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F01U ^ 2) = (q11EdgeS002G029082F01U * q11EdgeS002G029082F01U) := pow_two q11EdgeS002G029082F01U
  have hBridge8 : (q11EdgeS002G029082F01U ^ 2) = N3.frac (5849757559319403946021742280925310212921) (386895728095051713413007314598025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5849757559319403946021742280925310212921 : Int) * 15475829123802068536520292583921 + (567080483601616894140625000000 : Int) * 386895728095051713413007314598025000000) * (386895728095051713413007314598025000000 : Int) = (5863934571409444368375257905925310212921 : Int) * 386895728095051713413007314598025000000 * 15475829123802068536520292583921 := rfl
  have hBridge21 : ((q11EdgeS002G029082F01U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = N3.frac (5863934571409444368375257905925310212921) (386895728095051713413007314598025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G029082F01LogArgument = N3.frac (5863934571409444368375257905925310212921) (386895728095051713413007314598025000000) := rfl
  have hInt23 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5863934571409444368375257905925310212921 : Int) * 386895728095051713413007314598025000000 = (5863934571409444368375257905925310212921 : Int) * 386895728095051713413007314598025000000 := rfl
  have hBridge26 : ((q11EdgeS002G029082F01U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = q11EdgeS002G029082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G029082F01AtanArgument_exact : q11EdgeS002G029082F01U / q11EdgeS002G029082Y = q11EdgeS002G029082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G029082F01U = N3.frac (76483707803161608661) (19669665174960445000) := rfl
  have hBridge2 : q11EdgeS002G029082Y = N3.frac (753047464375000) (3933933034992089) := rfl
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (753047464375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (76483707803161608661 : Int) * 3933933034992089 * (3765237321875000000 : Int) = (76483707803161608661 : Int) * 19669665174960445000 * (753047464375000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G029082F01U / q11EdgeS002G029082Y) = N3.frac (76483707803161608661) (3765237321875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G029082F01AtanArgument = N3.frac (76483707803161608661) (3765237321875000000) := rfl
  have hInt10 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (76483707803161608661 : Int) * 3765237321875000000 = (76483707803161608661 : Int) * 3765237321875000000 := rfl
  have hBridge13 : (q11EdgeS002G029082F01U / q11EdgeS002G029082Y) = q11EdgeS002G029082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G029082F01LogK : Int := 4
def q11EdgeS002G029082F01LogDown : Rat := ((1041537773873 : Rat) / 1099511627776)
def q11EdgeS002G029082F01LogUp : Rat := ((520768886937 : Rat) / 549755813888)
def q11EdgeS002G029082F01LogY : Rat := ((-57973853903 : Rat) / 2141049401649)
theorem q11EdgeS002G029082F01LogK_exact : logRed q11EdgeS002G029082F01LogArgument = q11EdgeS002G029082F01LogK := by
  have hBridge1 : q11EdgeS002G029082F01LogArgument = N3.frac (5863934571409444368375257905925310212921) (386895728095051713413007314598025000000) := rfl
  have hInt2 : (386895728095051713413007314598025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-38515849614428574966005022959221614519 : Int) * 5863934571409444368375257905925310212921 + (583760444224308954956926473667452418531 : Int) * 386895728095051713413007314598025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G029082F01LogArgument.num = (5863934571409444368375257905925310212921 : Int) ∧ q11EdgeS002G029082F01LogArgument.den = (386895728095051713413007314598025000000 : Nat) := N3.canonical hInt2 (-38515849614428574966005022959221614519) (583760444224308954956926473667452418531) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 5863934571409444368375257905925310212921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5863934571409444368375257905925310212921 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5863934571409444368375257905925310212921 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 386895728095051713413007314598025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (386895728095051713413007314598025000000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 386895728095051713413007314598025000000 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6190331649520827414608117033568400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5863934571409444368375257905925310212921 : Int) * 1 * (6190331649520827414608117033568400000000 : Int) = (5863934571409444368375257905925310212921 : Int) * 386895728095051713413007314598025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G029082F01LogArgument / pow2z (4 : Int)) = N3.frac (5863934571409444368375257905925310212921) (6190331649520827414608117033568400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6190331649520827414608117033568400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6190331649520827414608117033568399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5863934571409444368375257905925310212921 : Int) * 3 ≤ (4 : Int) * 6190331649520827414608117033568400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7169522883854976553306694416497669361237 rfl
  have hBridge42 : (q11EdgeS002G029082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6190331649520827414608117033568400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6190331649520827414608117033568399999999 rfl
  have hInt45 : (2 : Int) * 6190331649520827414608117033568400000000 ≤ (5863934571409444368375257905925310212921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5211140415186678275909539650639130638763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G029082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 128 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G029082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G029082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5863934571409444368375257905925310212921 : Int) - (Nat.log2 386895728095051713413007314598025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G029082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G029082F01LogDown_exact : rdn (q11EdgeS002G029082F01LogArgument / pow2z q11EdgeS002G029082F01LogK) = q11EdgeS002G029082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G029082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G029082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G029082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F01LogArgument = N3.frac (5863934571409444368375257905925310212921) (386895728095051713413007314598025000000) := rfl
  have hInt10 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6190331649520827414608117033568400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5863934571409444368375257905925310212921 : Int) * 1 * (6190331649520827414608117033568400000000 : Int) = (5863934571409444368375257905925310212921 : Int) * 386895728095051713413007314598025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F01LogArgument / pow2z q11EdgeS002G029082F01LogK) = N3.frac (5863934571409444368375257905925310212921) (6190331649520827414608117033568400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6190331649520827414608117033568400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1041537773873 : Int) * 6190331649520827414608117033568400000000 ≤ (5863934571409444368375257905925310212921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4860455492027780728667158208112657693696 rfl
  have hInt18 : (5863934571409444368375257905925310212921 : Int) * 1099511627776 < ((1041537773873 : Int)+1) * 6190331649520827414608117033568400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1329876157493046685940958825455742306303 rfl
  have hBridge19 : (rdn (q11EdgeS002G029082F01LogArgument / pow2z q11EdgeS002G029082F01LogK)) = N3.frac (1041537773873) 1099511627776 := root129_rdn_cert (1041537773873 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G029082F01LogDown = N3.frac (1041537773873) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1041537773873 : Int) * 1099511627776 = (1041537773873 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G029082F01LogArgument / pow2z q11EdgeS002G029082F01LogK)) = q11EdgeS002G029082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G029082F01LogUp_exact : rup (q11EdgeS002G029082F01LogArgument / pow2z q11EdgeS002G029082F01LogK) = q11EdgeS002G029082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G029082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G029082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G029082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F01LogArgument = N3.frac (5863934571409444368375257905925310212921) (386895728095051713413007314598025000000) := rfl
  have hInt10 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6190331649520827414608117033568400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5863934571409444368375257905925310212921 : Int) * 1 * (6190331649520827414608117033568400000000 : Int) = (5863934571409444368375257905925310212921 : Int) * 386895728095051713413007314598025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F01LogArgument / pow2z q11EdgeS002G029082F01LogK) = N3.frac (5863934571409444368375257905925310212921) (6190331649520827414608117033568400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6190331649520827414608117033568400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1041537773874 : Int)-1) * 6190331649520827414608117033568400000000 < (5863934571409444368375257905925310212921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4860455492027780728667158208112657693695 rfl
  have hInt18 : (5863934571409444368375257905925310212921 : Int) * 1099511627776 ≤ (1041537773874 : Int) * 6190331649520827414608117033568400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1329876157493046685940958825455742306304 rfl
  have hBridge19 : (rup (q11EdgeS002G029082F01LogArgument / pow2z q11EdgeS002G029082F01LogK)) = N3.frac (1041537773874) 1099511627776 := root129_rup_cert (1041537773874 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G029082F01LogUp = N3.frac (520768886937) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1041537773874 : Int) * 549755813888 = (520768886937 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G029082F01LogArgument / pow2z q11EdgeS002G029082F01LogK)) = q11EdgeS002G029082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G029082F01LogY_exact : logCoordinate q11EdgeS002G029082F01LogDown = q11EdgeS002G029082F01LogY := by
  have hBridge1 : q11EdgeS002G029082F01LogDown = N3.frac (1041537773873) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1041537773873 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-57973853903 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G029082F01LogDown - (1 : Rat)) = N3.frac (-57973853903) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1041537773873 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2141049401649 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G029082F01LogDown + (1 : Rat)) = N3.frac (2141049401649) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-57973853903 : Int) * 1099511627776 * (2141049401649 : Int) = (-57973853903 : Int) * 1099511627776 * (2141049401649 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G029082F01LogDown - (1 : Rat)) / (q11EdgeS002G029082F01LogDown + (1 : Rat))) = N3.frac (-57973853903) (2141049401649) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G029082F01LogDown = ((q11EdgeS002G029082F01LogDown - (1 : Rat)) / (q11EdgeS002G029082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G029082F01LogDown = N3.frac (-57973853903) (2141049401649) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G029082F01LogY = N3.frac (-57973853903) (2141049401649) := rfl
  have hInt23 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-57973853903 : Int) * 2141049401649 = (-57973853903 : Int) * 2141049401649 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G029082F01LogDown = q11EdgeS002G029082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G029082F01LogH0 : Rat := ((111361672116140333981042866530121961375111262592831846335426946117163275247755538816877762242745770657549537972150283825474836 : Rat) / 111334450720284281013131268003606220927950927797821197351118874494490343459267280388034753456995585506552078414359703229780055)
def q11EdgeS002G029082F01LogH1 : Rat := ((8099273182991807425151061167086037849801698637296007081698291038893236768981258861849455840488114909 : Rat) / 24287129838997691229447629946901783321721561966945197287726382315212650849411474219301144309073424055)
def q11EdgeS002G029082F01LogH2 : Rat := ((1060181750835838364933297376397722984465833151947211150353928994841211237536 : Rat) / 5298132536696147815830500978086315918216127277774980100327655038917512268055)
def q11EdgeS002G029082F01LogH3 : Rat := ((231284843005580820578420490170971107729614926440055 : Rat) / 1618070640189714064182779771013972653164288188836877)
def q11EdgeS002G029082F01LogH4 : Rat := ((5606140739216027517567988 : Rat) / 50425017943316950163111211)
def q11EdgeS002G029082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082F01LogP1 : Rat := ((3360967736366388333409 : Rat) / 4584092540301540923919201)
def q11EdgeS002G029082F01LogP2 : Rat := ((11296104124895804431003160194906224545561281 : Rat) / 21013904418048234599776360662519125365769976478401)
def q11EdgeS002G029082F01LogP3 : Rat := ((37965841510410073818702563700370937637026666674118342134069136929 : Rat) / 96329682485384505742372745056114834876656859595908729096866455253045677601)
def q11EdgeS002G029082F01LogP4 : Rat := ((127601968400488007631507008248030589358969273539267047131236535900674778262999326360961 : Rat) / 441584178890867113262684180852759696758573853944458132504116042094775469989299531260020805619516801)
def q11EdgeS002G029082F01LogP5 : Rat := ((428866098890883592846379514357915422527660195122519876274168851264380039264913487255225154029378181549646049 : Rat) / 2024262740368805109329659418247385835053653232687658133656706808990733517441223279782450062854465191028219607533812785996001)
def q11EdgeS002G029082F01LogP6 : Rat := ((1441405121593576675316692175094709596157388901765541344271401207348333723783203592527936574152378770342590045871436912886951551041 : Rat) / 9279407727734994407377999328212708718526014317661997457839755913532655226869100564152416462053862099035987760977386907601658806595663862549233115201)
theorem q11EdgeS002G029082F01LogH6_exact : hsum (q11EdgeS002G029082F01LogY ^ 2) 6 0 = q11EdgeS002G029082F01LogH6 := by
  have hBridge1 : q11EdgeS002G029082F01LogY = N3.frac (-57973853903) (2141049401649) := rfl
  have hInt2 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57973853903 : Int) * (-57973853903 : Int) * (4584092540301540923919201 : Int) = (3360967736366388333409 : Int) * 2141049401649 * 2141049401649 := rfl
  have hBridge6 : (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogY) = N3.frac (3360967736366388333409) (4584092540301540923919201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F01LogY ^ 2) = (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogY) := pow_two q11EdgeS002G029082F01LogY
  have hBridge8 : (q11EdgeS002G029082F01LogY ^ 2) = N3.frac (3360967736366388333409) (4584092540301540923919201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G029082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G029082F01LogH5_exact : hsum (q11EdgeS002G029082F01LogY ^ 2) 5 1 = q11EdgeS002G029082F01LogH5 := by
  have hBridge1 : q11EdgeS002G029082F01LogY = N3.frac (-57973853903) (2141049401649) := rfl
  have hInt2 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57973853903 : Int) * (-57973853903 : Int) * (4584092540301540923919201 : Int) = (3360967736366388333409 : Int) * 2141049401649 * 2141049401649 := rfl
  have hBridge6 : (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogY) = N3.frac (3360967736366388333409) (4584092540301540923919201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F01LogY ^ 2) = (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogY) := pow_two q11EdgeS002G029082F01LogY
  have hBridge8 : (q11EdgeS002G029082F01LogY ^ 2) = N3.frac (3360967736366388333409) (4584092540301540923919201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3360967736366388333409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4584092540301540923919201 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G029082F01LogY ^ 2) * q11EdgeS002G029082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082F01LogY ^ 2) * q11EdgeS002G029082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082F01LogY ^ 2) * q11EdgeS002G029082F01LogH6)) = q11EdgeS002G029082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082F01LogY ^ 2) 5 0 q11EdgeS002G029082F01LogH6 q11EdgeS002G029082F01LogH5 q11EdgeS002G029082F01LogH6_exact hBridge32
theorem q11EdgeS002G029082F01LogH4_exact : hsum (q11EdgeS002G029082F01LogY ^ 2) 4 2 = q11EdgeS002G029082F01LogH4 := by
  have hBridge1 : q11EdgeS002G029082F01LogY = N3.frac (-57973853903) (2141049401649) := rfl
  have hInt2 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57973853903 : Int) * (-57973853903 : Int) * (4584092540301540923919201 : Int) = (3360967736366388333409 : Int) * 2141049401649 * 2141049401649 := rfl
  have hBridge6 : (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogY) = N3.frac (3360967736366388333409) (4584092540301540923919201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F01LogY ^ 2) = (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogY) := pow_two q11EdgeS002G029082F01LogY
  have hBridge8 : (q11EdgeS002G029082F01LogY ^ 2) = N3.frac (3360967736366388333409) (4584092540301540923919201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F01LogH4 = N3.frac (5606140739216027517567988) (50425017943316950163111211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50425017943316950163111211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3360967736366388333409 : Int) * (1 : Int) * (50425017943316950163111211 : Int) = (3360967736366388333409 : Int) * 4584092540301540923919201 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G029082F01LogY ^ 2) * q11EdgeS002G029082F01LogH5) = N3.frac (3360967736366388333409) (50425017943316950163111211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50425017943316950163111211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50425017943316950163111211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50425017943316950163111211 + (3360967736366388333409 : Int) * 9) * (50425017943316950163111211 : Int) = (5606140739216027517567988 : Int) * 9 * 50425017943316950163111211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082F01LogY ^ 2) * q11EdgeS002G029082F01LogH5)) = N3.frac (5606140739216027517567988) (50425017943316950163111211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50425017943316950163111211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50425017943316950163111211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5606140739216027517567988 : Int) * 50425017943316950163111211 = (5606140739216027517567988 : Int) * 50425017943316950163111211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082F01LogY ^ 2) * q11EdgeS002G029082F01LogH5)) = q11EdgeS002G029082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082F01LogY ^ 2) 4 1 q11EdgeS002G029082F01LogH5 q11EdgeS002G029082F01LogH4 q11EdgeS002G029082F01LogH5_exact hBridge32
theorem q11EdgeS002G029082F01LogH3_exact : hsum (q11EdgeS002G029082F01LogY ^ 2) 3 3 = q11EdgeS002G029082F01LogH3 := by
  have hBridge1 : q11EdgeS002G029082F01LogY = N3.frac (-57973853903) (2141049401649) := rfl
  have hInt2 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57973853903 : Int) * (-57973853903 : Int) * (4584092540301540923919201 : Int) = (3360967736366388333409 : Int) * 2141049401649 * 2141049401649 := rfl
  have hBridge6 : (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogY) = N3.frac (3360967736366388333409) (4584092540301540923919201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F01LogY ^ 2) = (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogY) := pow_two q11EdgeS002G029082F01LogY
  have hBridge8 : (q11EdgeS002G029082F01LogY ^ 2) = N3.frac (3360967736366388333409) (4584092540301540923919201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F01LogH3 = N3.frac (231284843005580820578420490170971107729614926440055) (1618070640189714064182779771013972653164288188836877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082F01LogH4 = N3.frac (5606140739216027517567988) (50425017943316950163111211) := rfl
  have hInt19 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50425017943316950163111211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (231152948598530580597539967287710379023469741262411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3360967736366388333409 : Int) * (5606140739216027517567988 : Int) * (231152948598530580597539967287710379023469741262411 : Int) = (18842058150034282982931840465818386592169311092 : Int) * 4584092540301540923919201 * 50425017943316950163111211 := rfl
  have hBridge23 : ((q11EdgeS002G029082F01LogY ^ 2) * q11EdgeS002G029082F01LogH4) = N3.frac (18842058150034282982931840465818386592169311092) (231152948598530580597539967287710379023469741262411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (231152948598530580597539967287710379023469741262411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1618070640189714064182779771013972653164288188836877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 231152948598530580597539967287710379023469741262411 + (18842058150034282982931840465818386592169311092 : Int) * 7) * (1618070640189714064182779771013972653164288188836877 : Int) = (231284843005580820578420490170971107729614926440055 : Int) * 7 * 231152948598530580597539967287710379023469741262411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082F01LogY ^ 2) * q11EdgeS002G029082F01LogH4)) = N3.frac (231284843005580820578420490170971107729614926440055) (1618070640189714064182779771013972653164288188836877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1618070640189714064182779771013972653164288188836877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1618070640189714064182779771013972653164288188836877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (231284843005580820578420490170971107729614926440055 : Int) * 1618070640189714064182779771013972653164288188836877 = (231284843005580820578420490170971107729614926440055 : Int) * 1618070640189714064182779771013972653164288188836877 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082F01LogY ^ 2) * q11EdgeS002G029082F01LogH4)) = q11EdgeS002G029082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082F01LogY ^ 2) 3 2 q11EdgeS002G029082F01LogH4 q11EdgeS002G029082F01LogH3 q11EdgeS002G029082F01LogH4_exact hBridge32
theorem q11EdgeS002G029082F01LogH2_exact : hsum (q11EdgeS002G029082F01LogY ^ 2) 2 4 = q11EdgeS002G029082F01LogH2 := by
  have hBridge1 : q11EdgeS002G029082F01LogY = N3.frac (-57973853903) (2141049401649) := rfl
  have hInt2 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57973853903 : Int) * (-57973853903 : Int) * (4584092540301540923919201 : Int) = (3360967736366388333409 : Int) * 2141049401649 * 2141049401649 := rfl
  have hBridge6 : (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogY) = N3.frac (3360967736366388333409) (4584092540301540923919201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F01LogY ^ 2) = (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogY) := pow_two q11EdgeS002G029082F01LogY
  have hBridge8 : (q11EdgeS002G029082F01LogY ^ 2) = N3.frac (3360967736366388333409) (4584092540301540923919201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F01LogH2 = N3.frac (1060181750835838364933297376397722984465833151947211150353928994841211237536) (5298132536696147815830500978086315918216127277774980100327655038917512268055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082F01LogH3 = N3.frac (231284843005580820578420490170971107729614926440055) (1618070640189714064182779771013972653164288188836877) := rfl
  have hInt19 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1618070640189714064182779771013972653164288188836877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1059626507339229563166100195617263183643225455554996020065531007783502453611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3360967736366388333409 : Int) * (231284843005580820578420490170971107729614926440055 : Int) * (1059626507339229563166100195617263183643225455554996020065531007783502453611 : Int) = (111048699321760353439436156091960164521539278443026057679597411541756785 : Int) * 4584092540301540923919201 * 1618070640189714064182779771013972653164288188836877 := rfl
  have hBridge23 : ((q11EdgeS002G029082F01LogY ^ 2) * q11EdgeS002G029082F01LogH3) = N3.frac (111048699321760353439436156091960164521539278443026057679597411541756785) (1059626507339229563166100195617263183643225455554996020065531007783502453611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1059626507339229563166100195617263183643225455554996020065531007783502453611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5298132536696147815830500978086315918216127277774980100327655038917512268055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1059626507339229563166100195617263183643225455554996020065531007783502453611 + (111048699321760353439436156091960164521539278443026057679597411541756785 : Int) * 5) * (5298132536696147815830500978086315918216127277774980100327655038917512268055 : Int) = (1060181750835838364933297376397722984465833151947211150353928994841211237536 : Int) * 5 * 1059626507339229563166100195617263183643225455554996020065531007783502453611 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082F01LogY ^ 2) * q11EdgeS002G029082F01LogH3)) = N3.frac (1060181750835838364933297376397722984465833151947211150353928994841211237536) (5298132536696147815830500978086315918216127277774980100327655038917512268055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5298132536696147815830500978086315918216127277774980100327655038917512268055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5298132536696147815830500978086315918216127277774980100327655038917512268055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1060181750835838364933297376397722984465833151947211150353928994841211237536 : Int) * 5298132536696147815830500978086315918216127277774980100327655038917512268055 = (1060181750835838364933297376397722984465833151947211150353928994841211237536 : Int) * 5298132536696147815830500978086315918216127277774980100327655038917512268055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082F01LogY ^ 2) * q11EdgeS002G029082F01LogH3)) = q11EdgeS002G029082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082F01LogY ^ 2) 2 3 q11EdgeS002G029082F01LogH3 q11EdgeS002G029082F01LogH2 q11EdgeS002G029082F01LogH3_exact hBridge32
theorem q11EdgeS002G029082F01LogH1_exact : hsum (q11EdgeS002G029082F01LogY ^ 2) 1 5 = q11EdgeS002G029082F01LogH1 := by
  have hBridge1 : q11EdgeS002G029082F01LogY = N3.frac (-57973853903) (2141049401649) := rfl
  have hInt2 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57973853903 : Int) * (-57973853903 : Int) * (4584092540301540923919201 : Int) = (3360967736366388333409 : Int) * 2141049401649 * 2141049401649 := rfl
  have hBridge6 : (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogY) = N3.frac (3360967736366388333409) (4584092540301540923919201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F01LogY ^ 2) = (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogY) := pow_two q11EdgeS002G029082F01LogY
  have hBridge8 : (q11EdgeS002G029082F01LogY ^ 2) = N3.frac (3360967736366388333409) (4584092540301540923919201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F01LogH1 = N3.frac (8099273182991807425151061167086037849801698637296007081698291038893236768981258861849455840488114909) (24287129838997691229447629946901783321721561966945197287726382315212650849411474219301144309073424055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082F01LogH2 = N3.frac (1060181750835838364933297376397722984465833151947211150353928994841211237536) (5298132536696147815830500978086315918216127277774980100327655038917512268055) := rfl
  have hInt19 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5298132536696147815830500978086315918216127277774980100327655038917512268055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24287129838997691229447629946901783321721561966945197287726382315212650849411474219301144309073424055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3360967736366388333409 : Int) * (1060181750835838364933297376397722984465833151947211150353928994841211237536 : Int) * (24287129838997691229447629946901783321721561966945197287726382315212650849411474219301144309073424055 : Int) = (3563236659243682001851184785443409227844648314274652456163600489019819177434122082407737463640224 : Int) * 4584092540301540923919201 * 5298132536696147815830500978086315918216127277774980100327655038917512268055 := rfl
  have hBridge23 : ((q11EdgeS002G029082F01LogY ^ 2) * q11EdgeS002G029082F01LogH2) = N3.frac (3563236659243682001851184785443409227844648314274652456163600489019819177434122082407737463640224) (24287129838997691229447629946901783321721561966945197287726382315212650849411474219301144309073424055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24287129838997691229447629946901783321721561966945197287726382315212650849411474219301144309073424055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24287129838997691229447629946901783321721561966945197287726382315212650849411474219301144309073424055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24287129838997691229447629946901783321721561966945197287726382315212650849411474219301144309073424055 + (3563236659243682001851184785443409227844648314274652456163600489019819177434122082407737463640224 : Int) * 3) * (24287129838997691229447629946901783321721561966945197287726382315212650849411474219301144309073424055 : Int) = (8099273182991807425151061167086037849801698637296007081698291038893236768981258861849455840488114909 : Int) * 3 * 24287129838997691229447629946901783321721561966945197287726382315212650849411474219301144309073424055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082F01LogY ^ 2) * q11EdgeS002G029082F01LogH2)) = N3.frac (8099273182991807425151061167086037849801698637296007081698291038893236768981258861849455840488114909) (24287129838997691229447629946901783321721561966945197287726382315212650849411474219301144309073424055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24287129838997691229447629946901783321721561966945197287726382315212650849411474219301144309073424055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24287129838997691229447629946901783321721561966945197287726382315212650849411474219301144309073424055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8099273182991807425151061167086037849801698637296007081698291038893236768981258861849455840488114909 : Int) * 24287129838997691229447629946901783321721561966945197287726382315212650849411474219301144309073424055 = (8099273182991807425151061167086037849801698637296007081698291038893236768981258861849455840488114909 : Int) * 24287129838997691229447629946901783321721561966945197287726382315212650849411474219301144309073424055 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082F01LogY ^ 2) * q11EdgeS002G029082F01LogH2)) = q11EdgeS002G029082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082F01LogY ^ 2) 1 4 q11EdgeS002G029082F01LogH2 q11EdgeS002G029082F01LogH1 q11EdgeS002G029082F01LogH2_exact hBridge32
theorem q11EdgeS002G029082F01LogH0_exact : hsum (q11EdgeS002G029082F01LogY ^ 2) 0 6 = q11EdgeS002G029082F01LogH0 := by
  have hBridge1 : q11EdgeS002G029082F01LogY = N3.frac (-57973853903) (2141049401649) := rfl
  have hInt2 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57973853903 : Int) * (-57973853903 : Int) * (4584092540301540923919201 : Int) = (3360967736366388333409 : Int) * 2141049401649 * 2141049401649 := rfl
  have hBridge6 : (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogY) = N3.frac (3360967736366388333409) (4584092540301540923919201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F01LogY ^ 2) = (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogY) := pow_two q11EdgeS002G029082F01LogY
  have hBridge8 : (q11EdgeS002G029082F01LogY ^ 2) = N3.frac (3360967736366388333409) (4584092540301540923919201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F01LogH0 = N3.frac (111361672116140333981042866530121961375111262592831846335426946117163275247755538816877762242745770657549537972150283825474836) (111334450720284281013131268003606220927950927797821197351118874494490343459267280388034753456995585506552078414359703229780055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082F01LogH1 = N3.frac (8099273182991807425151061167086037849801698637296007081698291038893236768981258861849455840488114909) (24287129838997691229447629946901783321721561966945197287726382315212650849411474219301144309073424055) := rfl
  have hInt19 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24287129838997691229447629946901783321721561966945197287726382315212650849411474219301144309073424055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (111334450720284281013131268003606220927950927797821197351118874494490343459267280388034753456995585506552078414359703229780055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3360967736366388333409 : Int) * (8099273182991807425151061167086037849801698637296007081698291038893236768981258861849455840488114909 : Int) * (111334450720284281013131268003606220927950927797821197351118874494490343459267280388034753456995585506552078414359703229780055 : Int) = (27221395856052967911598526515740447160334795010648984308071622672931788488258428843008785750185150997459557790580595694781 : Int) * 4584092540301540923919201 * 24287129838997691229447629946901783321721561966945197287726382315212650849411474219301144309073424055 := rfl
  have hBridge23 : ((q11EdgeS002G029082F01LogY ^ 2) * q11EdgeS002G029082F01LogH1) = N3.frac (27221395856052967911598526515740447160334795010648984308071622672931788488258428843008785750185150997459557790580595694781) (111334450720284281013131268003606220927950927797821197351118874494490343459267280388034753456995585506552078414359703229780055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (111334450720284281013131268003606220927950927797821197351118874494490343459267280388034753456995585506552078414359703229780055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (111334450720284281013131268003606220927950927797821197351118874494490343459267280388034753456995585506552078414359703229780055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 111334450720284281013131268003606220927950927797821197351118874494490343459267280388034753456995585506552078414359703229780055 + (27221395856052967911598526515740447160334795010648984308071622672931788488258428843008785750185150997459557790580595694781 : Int) * 1) * (111334450720284281013131268003606220927950927797821197351118874494490343459267280388034753456995585506552078414359703229780055 : Int) = (111361672116140333981042866530121961375111262592831846335426946117163275247755538816877762242745770657549537972150283825474836 : Int) * 1 * 111334450720284281013131268003606220927950927797821197351118874494490343459267280388034753456995585506552078414359703229780055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082F01LogY ^ 2) * q11EdgeS002G029082F01LogH1)) = N3.frac (111361672116140333981042866530121961375111262592831846335426946117163275247755538816877762242745770657549537972150283825474836) (111334450720284281013131268003606220927950927797821197351118874494490343459267280388034753456995585506552078414359703229780055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (111334450720284281013131268003606220927950927797821197351118874494490343459267280388034753456995585506552078414359703229780055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (111334450720284281013131268003606220927950927797821197351118874494490343459267280388034753456995585506552078414359703229780055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (111361672116140333981042866530121961375111262592831846335426946117163275247755538816877762242745770657549537972150283825474836 : Int) * 111334450720284281013131268003606220927950927797821197351118874494490343459267280388034753456995585506552078414359703229780055 = (111361672116140333981042866530121961375111262592831846335426946117163275247755538816877762242745770657549537972150283825474836 : Int) * 111334450720284281013131268003606220927950927797821197351118874494490343459267280388034753456995585506552078414359703229780055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082F01LogY ^ 2) * q11EdgeS002G029082F01LogH1)) = q11EdgeS002G029082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082F01LogY ^ 2) 0 5 q11EdgeS002G029082F01LogH1 q11EdgeS002G029082F01LogH0 q11EdgeS002G029082F01LogH1_exact hBridge32
theorem q11EdgeS002G029082F01LogP0_exact : (q11EdgeS002G029082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G029082F01LogP0 := by
  have hBridge1 : q11EdgeS002G029082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G029082F01LogP1_exact : (q11EdgeS002G029082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G029082F01LogP1 := by
  have hBridge1 : q11EdgeS002G029082F01LogP1 = N3.frac (3360967736366388333409) (4584092540301540923919201) := rfl
  have hBridge2 : q11EdgeS002G029082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082F01LogY = N3.frac (-57973853903) (2141049401649) := rfl
  have hInt4 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57973853903 : Int) * (-57973853903 : Int) * (4584092540301540923919201 : Int) = (3360967736366388333409 : Int) * 2141049401649 * 2141049401649 := rfl
  have hBridge8 : (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogY) = N3.frac (3360967736366388333409) (4584092540301540923919201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F01LogY ^ 2) = (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogY) := pow_two q11EdgeS002G029082F01LogY
  have hBridge10 : (q11EdgeS002G029082F01LogY ^ 2) = N3.frac (3360967736366388333409) (4584092540301540923919201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3360967736366388333409 : Int) * (4584092540301540923919201 : Int) = (3360967736366388333409 : Int) * 1 * 4584092540301540923919201 := rfl
  have hBridge15 : (q11EdgeS002G029082F01LogP0 * (q11EdgeS002G029082F01LogY ^ 2)) = N3.frac (3360967736366388333409) (4584092540301540923919201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3360967736366388333409 : Int) * 4584092540301540923919201 = (3360967736366388333409 : Int) * 4584092540301540923919201 := rfl
  have hBridge19 : (q11EdgeS002G029082F01LogP0 * (q11EdgeS002G029082F01LogY ^ 2)) = q11EdgeS002G029082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F01LogY ^ 2) 0 q11EdgeS002G029082F01LogP0 q11EdgeS002G029082F01LogP1 q11EdgeS002G029082F01LogP0_exact hBridge19
theorem q11EdgeS002G029082F01LogP2_exact : (q11EdgeS002G029082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G029082F01LogP2 := by
  have hBridge1 : q11EdgeS002G029082F01LogP2 = N3.frac (11296104124895804431003160194906224545561281) (21013904418048234599776360662519125365769976478401) := rfl
  have hBridge2 : q11EdgeS002G029082F01LogP1 = N3.frac (3360967736366388333409) (4584092540301540923919201) := rfl
  have hBridge3 : q11EdgeS002G029082F01LogY = N3.frac (-57973853903) (2141049401649) := rfl
  have hInt4 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57973853903 : Int) * (-57973853903 : Int) * (4584092540301540923919201 : Int) = (3360967736366388333409 : Int) * 2141049401649 * 2141049401649 := rfl
  have hBridge8 : (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogY) = N3.frac (3360967736366388333409) (4584092540301540923919201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F01LogY ^ 2) = (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogY) := pow_two q11EdgeS002G029082F01LogY
  have hBridge10 : (q11EdgeS002G029082F01LogY ^ 2) = N3.frac (3360967736366388333409) (4584092540301540923919201) := hBridge9.trans hBridge8
  have hInt11 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21013904418048234599776360662519125365769976478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3360967736366388333409 : Int) * (3360967736366388333409 : Int) * (21013904418048234599776360662519125365769976478401 : Int) = (11296104124895804431003160194906224545561281 : Int) * 4584092540301540923919201 * 4584092540301540923919201 := rfl
  have hBridge15 : (q11EdgeS002G029082F01LogP1 * (q11EdgeS002G029082F01LogY ^ 2)) = N3.frac (11296104124895804431003160194906224545561281) (21013904418048234599776360662519125365769976478401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21013904418048234599776360662519125365769976478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21013904418048234599776360662519125365769976478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11296104124895804431003160194906224545561281 : Int) * 21013904418048234599776360662519125365769976478401 = (11296104124895804431003160194906224545561281 : Int) * 21013904418048234599776360662519125365769976478401 := rfl
  have hBridge19 : (q11EdgeS002G029082F01LogP1 * (q11EdgeS002G029082F01LogY ^ 2)) = q11EdgeS002G029082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F01LogY ^ 2) 1 q11EdgeS002G029082F01LogP1 q11EdgeS002G029082F01LogP2 q11EdgeS002G029082F01LogP1_exact hBridge19
theorem q11EdgeS002G029082F01LogP3_exact : (q11EdgeS002G029082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G029082F01LogP3 := by
  have hBridge1 : q11EdgeS002G029082F01LogP3 = N3.frac (37965841510410073818702563700370937637026666674118342134069136929) (96329682485384505742372745056114834876656859595908729096866455253045677601) := rfl
  have hBridge2 : q11EdgeS002G029082F01LogP2 = N3.frac (11296104124895804431003160194906224545561281) (21013904418048234599776360662519125365769976478401) := rfl
  have hBridge3 : q11EdgeS002G029082F01LogY = N3.frac (-57973853903) (2141049401649) := rfl
  have hInt4 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57973853903 : Int) * (-57973853903 : Int) * (4584092540301540923919201 : Int) = (3360967736366388333409 : Int) * 2141049401649 * 2141049401649 := rfl
  have hBridge8 : (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogY) = N3.frac (3360967736366388333409) (4584092540301540923919201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F01LogY ^ 2) = (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogY) := pow_two q11EdgeS002G029082F01LogY
  have hBridge10 : (q11EdgeS002G029082F01LogY ^ 2) = N3.frac (3360967736366388333409) (4584092540301540923919201) := hBridge9.trans hBridge8
  have hInt11 : (21013904418048234599776360662519125365769976478401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96329682485384505742372745056114834876656859595908729096866455253045677601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11296104124895804431003160194906224545561281 : Int) * (3360967736366388333409 : Int) * (96329682485384505742372745056114834876656859595908729096866455253045677601 : Int) = (37965841510410073818702563700370937637026666674118342134069136929 : Int) * 21013904418048234599776360662519125365769976478401 * 4584092540301540923919201 := rfl
  have hBridge15 : (q11EdgeS002G029082F01LogP2 * (q11EdgeS002G029082F01LogY ^ 2)) = N3.frac (37965841510410073818702563700370937637026666674118342134069136929) (96329682485384505742372745056114834876656859595908729096866455253045677601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96329682485384505742372745056114834876656859595908729096866455253045677601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (96329682485384505742372745056114834876656859595908729096866455253045677601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37965841510410073818702563700370937637026666674118342134069136929 : Int) * 96329682485384505742372745056114834876656859595908729096866455253045677601 = (37965841510410073818702563700370937637026666674118342134069136929 : Int) * 96329682485384505742372745056114834876656859595908729096866455253045677601 := rfl
  have hBridge19 : (q11EdgeS002G029082F01LogP2 * (q11EdgeS002G029082F01LogY ^ 2)) = q11EdgeS002G029082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F01LogY ^ 2) 2 q11EdgeS002G029082F01LogP2 q11EdgeS002G029082F01LogP3 q11EdgeS002G029082F01LogP2_exact hBridge19
theorem q11EdgeS002G029082F01LogP4_exact : (q11EdgeS002G029082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G029082F01LogP4 := by
  have hBridge1 : q11EdgeS002G029082F01LogP4 = N3.frac (127601968400488007631507008248030589358969273539267047131236535900674778262999326360961) (441584178890867113262684180852759696758573853944458132504116042094775469989299531260020805619516801) := rfl
  have hBridge2 : q11EdgeS002G029082F01LogP3 = N3.frac (37965841510410073818702563700370937637026666674118342134069136929) (96329682485384505742372745056114834876656859595908729096866455253045677601) := rfl
  have hBridge3 : q11EdgeS002G029082F01LogY = N3.frac (-57973853903) (2141049401649) := rfl
  have hInt4 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57973853903 : Int) * (-57973853903 : Int) * (4584092540301540923919201 : Int) = (3360967736366388333409 : Int) * 2141049401649 * 2141049401649 := rfl
  have hBridge8 : (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogY) = N3.frac (3360967736366388333409) (4584092540301540923919201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F01LogY ^ 2) = (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogY) := pow_two q11EdgeS002G029082F01LogY
  have hBridge10 : (q11EdgeS002G029082F01LogY ^ 2) = N3.frac (3360967736366388333409) (4584092540301540923919201) := hBridge9.trans hBridge8
  have hInt11 : (96329682485384505742372745056114834876656859595908729096866455253045677601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (441584178890867113262684180852759696758573853944458132504116042094775469989299531260020805619516801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37965841510410073818702563700370937637026666674118342134069136929 : Int) * (3360967736366388333409 : Int) * (441584178890867113262684180852759696758573853944458132504116042094775469989299531260020805619516801 : Int) = (127601968400488007631507008248030589358969273539267047131236535900674778262999326360961 : Int) * 96329682485384505742372745056114834876656859595908729096866455253045677601 * 4584092540301540923919201 := rfl
  have hBridge15 : (q11EdgeS002G029082F01LogP3 * (q11EdgeS002G029082F01LogY ^ 2)) = N3.frac (127601968400488007631507008248030589358969273539267047131236535900674778262999326360961) (441584178890867113262684180852759696758573853944458132504116042094775469989299531260020805619516801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (441584178890867113262684180852759696758573853944458132504116042094775469989299531260020805619516801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (441584178890867113262684180852759696758573853944458132504116042094775469989299531260020805619516801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (127601968400488007631507008248030589358969273539267047131236535900674778262999326360961 : Int) * 441584178890867113262684180852759696758573853944458132504116042094775469989299531260020805619516801 = (127601968400488007631507008248030589358969273539267047131236535900674778262999326360961 : Int) * 441584178890867113262684180852759696758573853944458132504116042094775469989299531260020805619516801 := rfl
  have hBridge19 : (q11EdgeS002G029082F01LogP3 * (q11EdgeS002G029082F01LogY ^ 2)) = q11EdgeS002G029082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F01LogY ^ 2) 3 q11EdgeS002G029082F01LogP3 q11EdgeS002G029082F01LogP4 q11EdgeS002G029082F01LogP3_exact hBridge19
theorem q11EdgeS002G029082F01LogP5_exact : (q11EdgeS002G029082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G029082F01LogP5 := by
  have hBridge1 : q11EdgeS002G029082F01LogP5 = N3.frac (428866098890883592846379514357915422527660195122519876274168851264380039264913487255225154029378181549646049) (2024262740368805109329659418247385835053653232687658133656706808990733517441223279782450062854465191028219607533812785996001) := rfl
  have hBridge2 : q11EdgeS002G029082F01LogP4 = N3.frac (127601968400488007631507008248030589358969273539267047131236535900674778262999326360961) (441584178890867113262684180852759696758573853944458132504116042094775469989299531260020805619516801) := rfl
  have hBridge3 : q11EdgeS002G029082F01LogY = N3.frac (-57973853903) (2141049401649) := rfl
  have hInt4 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57973853903 : Int) * (-57973853903 : Int) * (4584092540301540923919201 : Int) = (3360967736366388333409 : Int) * 2141049401649 * 2141049401649 := rfl
  have hBridge8 : (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogY) = N3.frac (3360967736366388333409) (4584092540301540923919201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F01LogY ^ 2) = (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogY) := pow_two q11EdgeS002G029082F01LogY
  have hBridge10 : (q11EdgeS002G029082F01LogY ^ 2) = N3.frac (3360967736366388333409) (4584092540301540923919201) := hBridge9.trans hBridge8
  have hInt11 : (441584178890867113262684180852759696758573853944458132504116042094775469989299531260020805619516801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2024262740368805109329659418247385835053653232687658133656706808990733517441223279782450062854465191028219607533812785996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (127601968400488007631507008248030589358969273539267047131236535900674778262999326360961 : Int) * (3360967736366388333409 : Int) * (2024262740368805109329659418247385835053653232687658133656706808990733517441223279782450062854465191028219607533812785996001 : Int) = (428866098890883592846379514357915422527660195122519876274168851264380039264913487255225154029378181549646049 : Int) * 441584178890867113262684180852759696758573853944458132504116042094775469989299531260020805619516801 * 4584092540301540923919201 := rfl
  have hBridge15 : (q11EdgeS002G029082F01LogP4 * (q11EdgeS002G029082F01LogY ^ 2)) = N3.frac (428866098890883592846379514357915422527660195122519876274168851264380039264913487255225154029378181549646049) (2024262740368805109329659418247385835053653232687658133656706808990733517441223279782450062854465191028219607533812785996001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2024262740368805109329659418247385835053653232687658133656706808990733517441223279782450062854465191028219607533812785996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2024262740368805109329659418247385835053653232687658133656706808990733517441223279782450062854465191028219607533812785996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (428866098890883592846379514357915422527660195122519876274168851264380039264913487255225154029378181549646049 : Int) * 2024262740368805109329659418247385835053653232687658133656706808990733517441223279782450062854465191028219607533812785996001 = (428866098890883592846379514357915422527660195122519876274168851264380039264913487255225154029378181549646049 : Int) * 2024262740368805109329659418247385835053653232687658133656706808990733517441223279782450062854465191028219607533812785996001 := rfl
  have hBridge19 : (q11EdgeS002G029082F01LogP4 * (q11EdgeS002G029082F01LogY ^ 2)) = q11EdgeS002G029082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F01LogY ^ 2) 4 q11EdgeS002G029082F01LogP4 q11EdgeS002G029082F01LogP5 q11EdgeS002G029082F01LogP4_exact hBridge19
theorem q11EdgeS002G029082F01LogP6_exact : (q11EdgeS002G029082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G029082F01LogP6 := by
  have hBridge1 : q11EdgeS002G029082F01LogP6 = N3.frac (1441405121593576675316692175094709596157388901765541344271401207348333723783203592527936574152378770342590045871436912886951551041) (9279407727734994407377999328212708718526014317661997457839755913532655226869100564152416462053862099035987760977386907601658806595663862549233115201) := rfl
  have hBridge2 : q11EdgeS002G029082F01LogP5 = N3.frac (428866098890883592846379514357915422527660195122519876274168851264380039264913487255225154029378181549646049) (2024262740368805109329659418247385835053653232687658133656706808990733517441223279782450062854465191028219607533812785996001) := rfl
  have hBridge3 : q11EdgeS002G029082F01LogY = N3.frac (-57973853903) (2141049401649) := rfl
  have hInt4 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57973853903 : Int) * (-57973853903 : Int) * (4584092540301540923919201 : Int) = (3360967736366388333409 : Int) * 2141049401649 * 2141049401649 := rfl
  have hBridge8 : (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogY) = N3.frac (3360967736366388333409) (4584092540301540923919201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F01LogY ^ 2) = (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogY) := pow_two q11EdgeS002G029082F01LogY
  have hBridge10 : (q11EdgeS002G029082F01LogY ^ 2) = N3.frac (3360967736366388333409) (4584092540301540923919201) := hBridge9.trans hBridge8
  have hInt11 : (2024262740368805109329659418247385835053653232687658133656706808990733517441223279782450062854465191028219607533812785996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9279407727734994407377999328212708718526014317661997457839755913532655226869100564152416462053862099035987760977386907601658806595663862549233115201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (428866098890883592846379514357915422527660195122519876274168851264380039264913487255225154029378181549646049 : Int) * (3360967736366388333409 : Int) * (9279407727734994407377999328212708718526014317661997457839755913532655226869100564152416462053862099035987760977386907601658806595663862549233115201 : Int) = (1441405121593576675316692175094709596157388901765541344271401207348333723783203592527936574152378770342590045871436912886951551041 : Int) * 2024262740368805109329659418247385835053653232687658133656706808990733517441223279782450062854465191028219607533812785996001 * 4584092540301540923919201 := rfl
  have hBridge15 : (q11EdgeS002G029082F01LogP5 * (q11EdgeS002G029082F01LogY ^ 2)) = N3.frac (1441405121593576675316692175094709596157388901765541344271401207348333723783203592527936574152378770342590045871436912886951551041) (9279407727734994407377999328212708718526014317661997457839755913532655226869100564152416462053862099035987760977386907601658806595663862549233115201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9279407727734994407377999328212708718526014317661997457839755913532655226869100564152416462053862099035987760977386907601658806595663862549233115201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9279407727734994407377999328212708718526014317661997457839755913532655226869100564152416462053862099035987760977386907601658806595663862549233115201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1441405121593576675316692175094709596157388901765541344271401207348333723783203592527936574152378770342590045871436912886951551041 : Int) * 9279407727734994407377999328212708718526014317661997457839755913532655226869100564152416462053862099035987760977386907601658806595663862549233115201 = (1441405121593576675316692175094709596157388901765541344271401207348333723783203592527936574152378770342590045871436912886951551041 : Int) * 9279407727734994407377999328212708718526014317661997457839755913532655226869100564152416462053862099035987760977386907601658806595663862549233115201 := rfl
  have hBridge19 : (q11EdgeS002G029082F01LogP5 * (q11EdgeS002G029082F01LogY ^ 2)) = q11EdgeS002G029082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F01LogY ^ 2) 5 q11EdgeS002G029082F01LogP5 q11EdgeS002G029082F01LogP6 q11EdgeS002G029082F01LogP5_exact hBridge19
def q11EdgeS002G029082F01LogPositive : QI := ⟨((186808459429 : Rat) / 68719476736), ((1494467675433 : Rat) / 549755813888)⟩
theorem q11EdgeS002G029082F01LogPositive_exact : logPos q11EdgeS002G029082F01LogArgument q11EdgeS002G029082F01LogK = q11EdgeS002G029082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G029082F01LogArgument q11EdgeS002G029082F01LogK q11EdgeS002G029082F01LogDown q11EdgeS002G029082F01LogUp q11EdgeS002G029082F01LogY q11EdgeS002G029082F01LogH0 q11EdgeS002G029082F01LogP6 q11EdgeS002G029082F01LogPositive
    q11EdgeS002G029082F01LogDown_exact q11EdgeS002G029082F01LogUp_exact q11EdgeS002G029082F01LogY_exact q11EdgeS002G029082F01LogH0_exact q11EdgeS002G029082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F01LogDown = N3.frac (1041537773873) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G029082F01LogUp = N3.frac (520768886937) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G029082F01LogY = N3.frac (-57973853903) (2141049401649) := rfl
  have hBridge7 : q11EdgeS002G029082F01LogH0 = N3.frac (111361672116140333981042866530121961375111262592831846335426946117163275247755538816877762242745770657549537972150283825474836) (111334450720284281013131268003606220927950927797821197351118874494490343459267280388034753456995585506552078414359703229780055) := rfl
  have hBridge8 : q11EdgeS002G029082F01LogP6 = N3.frac (1441405121593576675316692175094709596157388901765541344271401207348333723783203592527936574152378770342590045871436912886951551041) (9279407727734994407377999328212708718526014317661997457839755913532655226869100564152416462053862099035987760977386907601658806595663862549233115201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1041537773873 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1041537773872 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G029082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2141049401649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2141049401648 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-57973853903 : Int) * 1 < (0 : Int) * 2141049401649 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57973853902 rfl
  have hBridge16 : q11EdgeS002G029082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G029082F01LogY) = N3.frac (57973853903) (2141049401649) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-57973853903) (2141049401649))
  have hInt18 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (111334450720284281013131268003606220927950927797821197351118874494490343459267280388034753456995585506552078414359703229780055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (238372559097584736930344872871013758092003435501159475834501809997098877210672711478765321428117632602037744058122171289577799515624310695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-57973853903 : Int) * (111361672116140333981042866530121961375111262592831846335426946117163275247755538816877762242745770657549537972150283825474836 : Int) * (238372559097584736930344872871013758092003435501159475834501809997098877210672711478765321428117632602037744058122171289577799515624310695 : Int) = (-6456065309654908570462605515797619137532509317926702434495787707325876840010355736028716858870512929671921158382591437258062091866884908 : Int) * 2141049401649 * 111334450720284281013131268003606220927950927797821197351118874494490343459267280388034753456995585506552078414359703229780055 := rfl
  have hBridge22 : (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogH0) = N3.frac (-6456065309654908570462605515797619137532509317926702434495787707325876840010355736028716858870512929671921158382591437258062091866884908) (238372559097584736930344872871013758092003435501159475834501809997098877210672711478765321428117632602037744058122171289577799515624310695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (238372559097584736930344872871013758092003435501159475834501809997098877210672711478765321428117632602037744058122171289577799515624310695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (238372559097584736930344872871013758092003435501159475834501809997098877210672711478765321428117632602037744058122171289577799515624310695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6456065309654908570462605515797619137532509317926702434495787707325876840010355736028716858870512929671921158382591437258062091866884908 : Int) * (238372559097584736930344872871013758092003435501159475834501809997098877210672711478765321428117632602037744058122171289577799515624310695 : Int) = (-12912130619309817140925211031595238275065018635853404868991575414651753680020711472057433717741025859343842316765182874516124183733769816 : Int) * 1 * 238372559097584736930344872871013758092003435501159475834501809997098877210672711478765321428117632602037744058122171289577799515624310695 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogH0)) = N3.frac (-12912130619309817140925211031595238275065018635853404868991575414651753680020711472057433717741025859343842316765182874516124183733769816) (238372559097584736930344872871013758092003435501159475834501809997098877210672711478765321428117632602037744058122171289577799515624310695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9279407727734994407377999328212708718526014317661997457839755913532655226869100564152416462053862099035987760977386907601658806595663862549233115201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19867670363124116477955026812636543966397648516071026669733968502793300855310300110525339604917878960750560775358321469940098037501497527588967741104917336366449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57973853903 : Int) * (1441405121593576675316692175094709596157388901765541344271401207348333723783203592527936574152378770342590045871436912886951551041 : Int) * (19867670363124116477955026812636543966397648516071026669733968502793300855310300110525339604917878960750560775358321469940098037501497527588967741104917336366449 : Int) = (83563809934301964718038378416163989315840594384909112652496439575910109333095401518519337395960332891760104577972751908389467175090181563023 : Int) * 2141049401649 * 9279407727734994407377999328212708718526014317661997457839755913532655226869100564152416462053862099035987760977386907601658806595663862549233115201 := rfl
  have hBridge32 : ((-q11EdgeS002G029082F01LogY) * q11EdgeS002G029082F01LogP6) = N3.frac (83563809934301964718038378416163989315840594384909112652496439575910109333095401518519337395960332891760104577972751908389467175090181563023) (19867670363124116477955026812636543966397648516071026669733968502793300855310300110525339604917878960750560775358321469940098037501497527588967741104917336366449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2141049401649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-57973853903 : Int) * (-57973853903 : Int) * (4584092540301540923919201 : Int) = (3360967736366388333409 : Int) * 2141049401649 * 2141049401649 := rfl
  have hBridge37 : (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogY) = N3.frac (3360967736366388333409) (4584092540301540923919201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G029082F01LogY ^ 2) = (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogY) := pow_two q11EdgeS002G029082F01LogY
  have hBridge39 : (q11EdgeS002G029082F01LogY ^ 2) = N3.frac (3360967736366388333409) (4584092540301540923919201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4584092540301540923919201 - (3360967736366388333409 : Int) * 1) * (4584092540301540923919201 : Int) = (4580731572565174535585792 : Int) * 1 * 4584092540301540923919201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G029082F01LogY ^ 2)) = N3.frac (4580731572565174535585792) (4584092540301540923919201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19867670363124116477955026812636543966397648516071026669733968502793300855310300110525339604917878960750560775358321469940098037501497527588967741104917336366449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4584092540301540923919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19853103772572078796118533372094115535796736676540623160364993875446537533354417788872940139467296547361483997161327988128583383465083153508260289192704509739008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4580731572565174535585792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (83563809934301964718038378416163989315840594384909112652496439575910109333095401518519337395960332891760104577972751908389467175090181563023 : Int) * 4584092540301540923919201 * (19853103772572078796118533372094115535796736676540623160364993875446537533354417788872940139467296547361483997161327988128583383465083153508260289192704509739008 : Int) = (83563809934301964718038378416163989315840594384909112652496439575910109333095401518519337395960332891760104577972751908389467175090181563023 : Int) * 19867670363124116477955026812636543966397648516071026669733968502793300855310300110525339604917878960750560775358321469940098037501497527588967741104917336366449 * (4580731572565174535585792 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G029082F01LogY) * q11EdgeS002G029082F01LogP6) / ((1 : Rat) - (q11EdgeS002G029082F01LogY ^ 2))) = N3.frac (83563809934301964718038378416163989315840594384909112652496439575910109333095401518519337395960332891760104577972751908389467175090181563023) (19853103772572078796118533372094115535796736676540623160364993875446537533354417788872940139467296547361483997161327988128583383465083153508260289192704509739008) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19853103772572078796118533372094115535796736676540623160364993875446537533354417788872940139467296547361483997161327988128583383465083153508260289192704509739008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9926551886286039398059266686047057767898368338270311580182496937723268766677208894436470069733648273680741998580663994064291691732541576754130144596352254869504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (83563809934301964718038378416163989315840594384909112652496439575910109333095401518519337395960332891760104577972751908389467175090181563023 : Int) * (9926551886286039398059266686047057767898368338270311580182496937723268766677208894436470069733648273680741998580663994064291691732541576754130144596352254869504 : Int) = (83563809934301964718038378416163989315840594384909112652496439575910109333095401518519337395960332891760104577972751908389467175090181563023 : Int) * 1 * 19853103772572078796118533372094115535796736676540623160364993875446537533354417788872940139467296547361483997161327988128583383465083153508260289192704509739008 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G029082F01LogY) * q11EdgeS002G029082F01LogP6) / ((1 : Rat) - (q11EdgeS002G029082F01LogY ^ 2)))) = N3.frac (83563809934301964718038378416163989315840594384909112652496439575910109333095401518519337395960332891760104577972751908389467175090181563023) (9926551886286039398059266686047057767898368338270311580182496937723268766677208894436470069733648273680741998580663994064291691732541576754130144596352254869504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G029082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G029082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G029082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G029082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((520768886937 : Int) * 1099511627776 - (1041537773873 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G029082F01LogUp - q11EdgeS002G029082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1041537773873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1041537773873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1041537773873 : Int) = (1 : Int) * 1099511627776 * (1041537773873 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G029082F01LogUp - q11EdgeS002G029082F01LogDown) / q11EdgeS002G029082F01LogDown) = N3.frac (1) (1041537773873) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (238372559097584736930344872871013758092003435501159475834501809997098877210672711478765321428117632602037744058122171289577799515624310695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9926551886286039398059266686047057767898368338270311580182496937723268766677208894436470069733648273680741998580663994064291691732541576754130144596352254869504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (545960353745732166893259667732588177234410258604867136910037331574779782167246489194005853835350655052440809921936519673536043045289786721477157952799374017822720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-12912130619309817140925211031595238275065018635853404868991575414651753680020711472057433717741025859343842316765182874516124183733769816 : Int) * 9926551886286039398059266686047057767898368338270311580182496937723268766677208894436470069733648273680741998580663994064291691732541576754130144596352254869504 - (83563809934301964718038378416163989315840594384909112652496439575910109333095401518519337395960332891760104577972751908389467175090181563023 : Int) * 238372559097584736930344872871013758092003435501159475834501809997098877210672711478765321428117632602037744058122171289577799515624310695) * (545960353745732166893259667732588177234410258604867136910037331574779782167246489194005853835350655052440809921936519673536043045289786721477157952799374017822720 : Int) = (-29573502198478999831183208649634192813806471582372206746871184253993584578961108512823059471555033024979485285306058614215584394398067395313604739326264009993401 : Int) * 238372559097584736930344872871013758092003435501159475834501809997098877210672711478765321428117632602037744058122171289577799515624310695 * 9926551886286039398059266686047057767898368338270311580182496937723268766677208894436470069733648273680741998580663994064291691732541576754130144596352254869504 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082F01LogY) * q11EdgeS002G029082F01LogP6) / ((1 : Rat) - (q11EdgeS002G029082F01LogY ^ 2))))) = N3.frac (-29573502198478999831183208649634192813806471582372206746871184253993584578961108512823059471555033024979485285306058614215584394398067395313604739326264009993401) (545960353745732166893259667732588177234410258604867136910037331574779782167246489194005853835350655052440809921936519673536043045289786721477157952799374017822720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G029082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (545960353745732166893259667732588177234410258604867136910037331574779782167246489194005853835350655052440809921936519673536043045289786721477157952799374017822720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (52066836714337555589033095143565004085007692203985894862178548009374597756123207969093881019148889069789963714784290282586674026993731186053958697585999872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-29573502198478999831183208649634192813806471582372206746871184253993584578961108512823059471555033024979485285306058614215584394398067395313604739326264009993401 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 545960353745732166893259667732588177234410258604867136910037331574779782167246489194005853835350655052440809921936519673536043045289786721477157952799374017822720) * (52066836714337555589033095143565004085007692203985894862178548009374597756123207969093881019148889069789963714784290282586674026993731186053958697585999872000000000000000000000 : Int) = (141539575327585173708772762553569072421329784216003122761218952076549882471909333885495971624840273808308382762532199008937439304745467586311934224988311162147051095452596062871 : Int) * 545960353745732166893259667732588177234410258604867136910037331574779782167246489194005853835350655052440809921936519673536043045289786721477157952799374017822720 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082F01LogY) * q11EdgeS002G029082F01LogP6) / ((1 : Rat) - (q11EdgeS002G029082F01LogY ^ 2))))) + ((q11EdgeS002G029082F01LogK : Rat) * L2.lo)) = N3.frac (141539575327585173708772762553569072421329784216003122761218952076549882471909333885495971624840273808308382762532199008937439304745467586311934224988311162147051095452596062871) (52066836714337555589033095143565004085007692203985894862178548009374597756123207969093881019148889069789963714784290282586674026993731186053958697585999872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (238372559097584736930344872871013758092003435501159475834501809997098877210672711478765321428117632602037744058122171289577799515624310695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9926551886286039398059266686047057767898368338270311580182496937723268766677208894436470069733648273680741998580663994064291691732541576754130144596352254869504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (181986784581910722297753222577529392411470086201622378970012443858259927389082163064668617945116885017480269973978839891178681015096595573825719317599791339274240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-12912130619309817140925211031595238275065018635853404868991575414651753680020711472057433717741025859343842316765182874516124183733769816 : Int) * 9926551886286039398059266686047057767898368338270311580182496937723268766677208894436470069733648273680741998580663994064291691732541576754130144596352254869504 + (83563809934301964718038378416163989315840594384909112652496439575910109333095401518519337395960332891760104577972751908389467175090181563023 : Int) * 238372559097584736930344872871013758092003435501159475834501809997098877210672711478765321428117632602037744058122171289577799515624310695) * (181986784581910722297753222577529392411470086201622378970012443858259927389082163064668617945116885017480269973978839891178681015096595573825719317599791339274240 : Int) = (-9857834066159666607330396518953658898274083318864722640709572957217860729062166719824315814971512952647452723916807332040657630273688228463587783355448012686957 : Int) * 238372559097584736930344872871013758092003435501159475834501809997098877210672711478765321428117632602037744058122171289577799515624310695 * 9926551886286039398059266686047057767898368338270311580182496937723268766677208894436470069733648273680741998580663994064291691732541576754130144596352254869504 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082F01LogY) * q11EdgeS002G029082F01LogP6) / ((1 : Rat) - (q11EdgeS002G029082F01LogY ^ 2))))) = N3.frac (-9857834066159666607330396518953658898274083318864722640709572957217860729062166719824315814971512952647452723916807332040657630273688228463587783355448012686957) (181986784581910722297753222577529392411470086201622378970012443858259927389082163064668617945116885017480269973978839891178681015096595573825719317599791339274240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (181986784581910722297753222577529392411470086201622378970012443858259927389082163064668617945116885017480269973978839891178681015096595573825719317599791339274240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1041537773873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (181986784581910722297753222577529392411470086201622378970012443858259927389082163064668617945116885017480269973978839891178681015096595573825719317599791339274240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-9857834066159666607330396518953658898274083318864722640709572957217860729062166719824315814971512952647452723916807332040657630273688228463587783355448012686957 : Int) * 1041537773873 + (1 : Int) * 181986784581910722297753222577529392411470086201622378970012443858259927389082163064668617945116885017480269973978839891178681015096595573825719317599791339274240) * (181986784581910722297753222577529392411470086201622378970012443858259927389082163064668617945116885017480269973978839891178681015096595573825719317599791339274240 : Int) = (-9857834065984937673683385751132074743141107239100036114484996902811087381667547748944630012652845713566033076451557967784699776601368775524110269890689735444077 : Int) * 181986784581910722297753222577529392411470086201622378970012443858259927389082163064668617945116885017480269973978839891178681015096595573825719317599791339274240 * 1041537773873 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082F01LogY) * q11EdgeS002G029082F01LogP6) / ((1 : Rat) - (q11EdgeS002G029082F01LogY ^ 2))))) + ((q11EdgeS002G029082F01LogUp - q11EdgeS002G029082F01LogDown) / q11EdgeS002G029082F01LogDown)) = N3.frac (-9857834065984937673683385751132074743141107239100036114484996902811087381667547748944630012652845713566033076451557967784699776601368775524110269890689735444077) (181986784581910722297753222577529392411470086201622378970012443858259927389082163064668617945116885017480269973978839891178681015096595573825719317599791339274240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G029082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (181986784581910722297753222577529392411470086201622378970012443858259927389082163064668617945116885017480269973978839891178681015096595573825719317599791339274240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17355612238112518529677698381188334695002564067995298287392849336458199252041069323031293673049629689929987904928096760862224675664577062017986232528666624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-9857834065984937673683385751132074743141107239100036114484996902811087381667547748944630012652845713566033076451557967784699776601368775524110269890689735444077 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 181986784581910722297753222577529392411470086201622378970012443858259927389082163064668617945116885017480269973978839891178681015096595573825719317599791339274240) * (17355612238112518529677698381188334695002564067995298287392849336458199252041069323031293673049629689929987904928096760862224675664577062017986232528666624000000000000000000000 : Int) = (47179858442545054686254436985172695607650730981089253604794599962431064815846971876636076863198300403889500843917287776025997539151812914062552309699019991624900217897549031203 : Int) * 181986784581910722297753222577529392411470086201622378970012443858259927389082163064668617945116885017480269973978839891178681015096595573825719317599791339274240 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082F01LogY) * q11EdgeS002G029082F01LogP6) / ((1 : Rat) - (q11EdgeS002G029082F01LogY ^ 2))))) + ((q11EdgeS002G029082F01LogUp - q11EdgeS002G029082F01LogDown) / q11EdgeS002G029082F01LogDown)) + ((q11EdgeS002G029082F01LogK : Rat) * L2.hi)) = N3.frac (47179858442545054686254436985172695607650730981089253604794599962431064815846971876636076863198300403889500843917287776025997539151812914062552309699019991624900217897549031203) (17355612238112518529677698381188334695002564067995298287392849336458199252041069323031293673049629689929987904928096760862224675664577062017986232528666624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (52066836714337555589033095143565004085007692203985894862178548009374597756123207969093881019148889069789963714784290282586674026993731186053958697585999872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2988935350864 : Int) * 52066836714337555589033095143565004085007692203985894862178548009374597756123207969093881019148889069789963714784290282586674026993731186053958697585999872000000000000000000000 ≤ (141539575327585173708772762553569072421329784216003122761218952076549882471909333885495971624840273808308382762532199008937439304745467586311934224988311162147051095452596062871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9824125977720703127709279812680965988927376694352445814164529343534579612690426193582396506208745583226296071151619746587057467392672806568023234915335631327848532302045904896 rfl
  have hInt115 : (141539575327585173708772762553569072421329784216003122761218952076549882471909333885495971624840273808308382762532199008937439304745467586311934224988311162147051095452596062871 : Int) * 1099511627776 < ((2988935350864 : Int)+1) * 52066836714337555589033095143565004085007692203985894862178548009374597756123207969093881019148889069789963714784290282586674026993731186053958697585999872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42242710736616852461323815330884038096080315509633449048014018665840018143432781775511484512940143486563667643632670535999616559601058379485935462670664240672151467697954095103 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082F01LogY) * q11EdgeS002G029082F01LogP6) / ((1 : Rat) - (q11EdgeS002G029082F01LogY ^ 2))))) + ((q11EdgeS002G029082F01LogK : Rat) * L2.lo))) = N3.frac (2988935350864) 1099511627776 := root129_rdn_cert (2988935350864 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17355612238112518529677698381188334695002564067995298287392849336458199252041069323031293673049629689929987904928096760862224675664577062017986232528666624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2988935350866 : Int)-1) * 17355612238112518529677698381188334695002564067995298287392849336458199252041069323031293673049629689929987904928096760862224675664577062017986232528666624000000000000000000000 < (47179858442545054686254436985172695607650730981089253604794599962431064815846971876636076863198300403889500843917287776025997539151812914062552309699019991624900217897549031203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4240753451527655726850846785279065645550100749706665268558304055411623776298554990365834727973758630155636400967951885016639607774346258508291647404896034111223698782345494527 rfl
  have hInt119 : (47179858442545054686254436985172695607650730981089253604794599962431064815846971876636076863198300403889500843917287776025997539151812914062552309699019991624900217897549031203 : Int) * 1099511627776 ≤ (2988935350866 : Int) * 17355612238112518529677698381188334695002564067995298287392849336458199252041069323031293673049629689929987904928096760862224675664577062017986232528666624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13114858786584862802826851595909269049452463318288633018834545281046575475742514332665458945075871059774351503960144875845585067890230803509694585123770589888776301217654505472 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082F01LogY) * q11EdgeS002G029082F01LogP6) / ((1 : Rat) - (q11EdgeS002G029082F01LogY ^ 2))))) + ((q11EdgeS002G029082F01LogUp - q11EdgeS002G029082F01LogDown) / q11EdgeS002G029082F01LogDown)) + ((q11EdgeS002G029082F01LogK : Rat) * L2.hi))) = N3.frac (2988935350866) 1099511627776 := root129_rup_cert (2988935350866 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G029082F01LogPositive.lo = N3.frac (186808459429) (68719476736) := rfl
  have hBridge122 : q11EdgeS002G029082F01LogPositive.hi = N3.frac (1494467675433) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2988935350864 : Int) * 68719476736 = (186808459429 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082F01LogY) * q11EdgeS002G029082F01LogP6) / ((1 : Rat) - (q11EdgeS002G029082F01LogY ^ 2))))) + ((q11EdgeS002G029082F01LogK : Rat) * L2.lo))) = q11EdgeS002G029082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2988935350866 : Int) * 549755813888 = (1494467675433 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G029082F01LogY * q11EdgeS002G029082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082F01LogY) * q11EdgeS002G029082F01LogP6) / ((1 : Rat) - (q11EdgeS002G029082F01LogY ^ 2))))) + ((q11EdgeS002G029082F01LogUp - q11EdgeS002G029082F01LogDown) / q11EdgeS002G029082F01LogDown)) + ((q11EdgeS002G029082F01LogK : Rat) * L2.hi))) = q11EdgeS002G029082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G029082F01LogValue : QI := ⟨((186808459429 : Rat) / 68719476736), ((1494467675433 : Rat) / 549755813888)⟩
theorem q11EdgeS002G029082F01LogValue_exact : logI q11EdgeS002G029082F01LogArgument = q11EdgeS002G029082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G029082F01LogArgument q11EdgeS002G029082F01LogK q11EdgeS002G029082F01LogPositive q11EdgeS002G029082F01LogValue q11EdgeS002G029082F01LogK_exact q11EdgeS002G029082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F01LogArgument = N3.frac (5863934571409444368375257905925310212921) (386895728095051713413007314598025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (386895728095051713413007314598025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386895728095051713413007314598024999999 rfl
  have hInt7 : (0 : Int) * 386895728095051713413007314598025000000 < (5863934571409444368375257905925310212921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5863934571409444368375257905925310212920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G029082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082F01LogPositive.lo = N3.frac (186808459429) (68719476736) := rfl
  have hBridge10 : q11EdgeS002G029082F01LogPositive.hi = N3.frac (1494467675433) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G029082F01LogValue.lo = N3.frac (186808459429) (68719476736) := rfl
  have hBridge12 : q11EdgeS002G029082F01LogValue.hi = N3.frac (1494467675433) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (186808459429 : Int) * 68719476736 = (186808459429 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS002G029082F01LogPositive.lo = q11EdgeS002G029082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1494467675433 : Int) * 549755813888 = (1494467675433 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G029082F01LogPositive.hi = q11EdgeS002G029082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G029082F01AtanMagnitude : Rat := ((76483707803161608661 : Rat) / 3765237321875000000)
def q11EdgeS002G029082F01AtanReduced : Rat := ((3765237321875000000 : Rat) / 76483707803161608661)
def q11EdgeS002G029082F01AtanRatio : Rat := ((3765237321875000000 : Rat) / 76483707803161608661)
def q11EdgeS002G029082F01AtanDown : Rat := ((211438117 : Rat) / 4294967296)
def q11EdgeS002G029082F01AtanUp : Rat := ((54128157953 : Rat) / 1099511627776)
def q11EdgeS002G029082F01AtanIndex : Nat := 0
theorem q11EdgeS002G029082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G029082F01AtanArgument = q11EdgeS002G029082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G029082F01AtanArgument = N3.frac (76483707803161608661) (3765237321875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt5 : (0 : Int) * 3765237321875000000 ≤ (76483707803161608661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76483707803161608661 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G029082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G029082F01AtanMagnitude = N3.frac (76483707803161608661) (3765237321875000000) := rfl
  have hInt8 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (76483707803161608661 : Int) * 3765237321875000000 = (76483707803161608661 : Int) * 3765237321875000000 := rfl
  have hBridge11 : q11EdgeS002G029082F01AtanArgument = q11EdgeS002G029082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G029082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G029082F01AtanMagnitude = q11EdgeS002G029082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G029082F01AtanMagnitude = N3.frac (76483707803161608661) (3765237321875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt5 : (1 : Int) * 3765237321875000000 < (76483707803161608661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72718470481286608660 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G029082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76483707803161608661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (76483707803161608661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3765237321875000000 * (76483707803161608661 : Int) = (3765237321875000000 : Int) * 1 * (76483707803161608661 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G029082F01AtanMagnitude) = N3.frac (3765237321875000000) (76483707803161608661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G029082F01AtanReduced = N3.frac (3765237321875000000) (76483707803161608661) := rfl
  have hInt14 : (76483707803161608661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (76483707803161608661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3765237321875000000 : Int) * 76483707803161608661 = (3765237321875000000 : Int) * 76483707803161608661 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G029082F01AtanMagnitude) = q11EdgeS002G029082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G029082F01AtanIndex_exact : atIdx q11EdgeS002G029082F01AtanReduced = q11EdgeS002G029082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G029082F01AtanReduced = N3.frac (3765237321875000000) (76483707803161608661) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (76483707803161608661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76483707803161608660 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3765237321875000000 : Int) * 8 < (1 : Int) * 76483707803161608661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46361809228161608660 rfl
  have hBridge13 : q11EdgeS002G029082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G029082F01AtanIndex]
theorem q11EdgeS002G029082F01AtanRatio_exact : (q11EdgeS002G029082F01AtanReduced - (q11EdgeS002G029082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G029082F01AtanReduced * ((q11EdgeS002G029082F01AtanIndex : Rat) / 4)) = q11EdgeS002G029082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G029082F01AtanReduced = N3.frac (3765237321875000000) (76483707803161608661) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G029082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G029082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G029082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G029082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (76483707803161608661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76483707803161608661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3765237321875000000 : Int) * 1 - (0 : Int) * 76483707803161608661) * (76483707803161608661 : Int) = (3765237321875000000 : Int) * 76483707803161608661 * 1 := rfl
  have hBridge16 : (q11EdgeS002G029082F01AtanReduced - ((q11EdgeS002G029082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (3765237321875000000) (76483707803161608661) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (76483707803161608661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3765237321875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 76483707803161608661 * 1 := rfl
  have hBridge22 : (q11EdgeS002G029082F01AtanReduced * ((q11EdgeS002G029082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G029082F01AtanReduced * ((q11EdgeS002G029082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (76483707803161608661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76483707803161608661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3765237321875000000 : Int) * 1 * (76483707803161608661 : Int) = (3765237321875000000 : Int) * 76483707803161608661 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G029082F01AtanReduced - ((q11EdgeS002G029082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082F01AtanReduced * ((q11EdgeS002G029082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3765237321875000000) (76483707803161608661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G029082F01AtanRatio = N3.frac (3765237321875000000) (76483707803161608661) := rfl
  have hInt35 : (76483707803161608661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (76483707803161608661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3765237321875000000 : Int) * 76483707803161608661 = (3765237321875000000 : Int) * 76483707803161608661 := rfl
  have hBridge38 : ((q11EdgeS002G029082F01AtanReduced - ((q11EdgeS002G029082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082F01AtanReduced * ((q11EdgeS002G029082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G029082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G029082F01AtanDown_exact : rdn q11EdgeS002G029082F01AtanRatio = q11EdgeS002G029082F01AtanDown := by
  have hBridge1 : q11EdgeS002G029082F01AtanRatio = N3.frac (3765237321875000000) (76483707803161608661) := rfl
  have hInt2 : 0 < (76483707803161608661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (54128157952 : Int) * 76483707803161608661 ≤ (3765237321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13581623814980777728 rfl
  have hInt4 : (3765237321875000000 : Int) * 1099511627776 < ((54128157952 : Int)+1) * 76483707803161608661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62902083988180830932 rfl
  have hBridge5 : (rdn q11EdgeS002G029082F01AtanRatio) = N3.frac (54128157952) 1099511627776 := root129_rdn_cert (54128157952 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082F01AtanDown = N3.frac (211438117) (4294967296) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54128157952 : Int) * 4294967296 = (211438117 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G029082F01AtanRatio) = q11EdgeS002G029082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G029082F01AtanUp_exact : rup q11EdgeS002G029082F01AtanRatio = q11EdgeS002G029082F01AtanUp := by
  have hBridge1 : q11EdgeS002G029082F01AtanRatio = N3.frac (3765237321875000000) (76483707803161608661) := rfl
  have hInt2 : 0 < (76483707803161608661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((54128157953 : Int)-1) * 76483707803161608661 < (3765237321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13581623814980777727 rfl
  have hInt4 : (3765237321875000000 : Int) * 1099511627776 ≤ (54128157953 : Int) * 76483707803161608661 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62902083988180830933 rfl
  have hBridge5 : (rup q11EdgeS002G029082F01AtanRatio) = N3.frac (54128157953) 1099511627776 := root129_rup_cert (54128157953 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082F01AtanUp = N3.frac (54128157953) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54128157953 : Int) * 1099511627776 = (54128157953 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G029082F01AtanRatio) = q11EdgeS002G029082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G029082F01AtanH0 : Rat := ((672293161263893245725369229319119124881462914056959585770343267169265606926891887980842646785220023 : Rat) / (315 * 2 ^ 320))
def q11EdgeS002G029082F01AtanH1 : Rat := ((12140520567311784476586343346609922317568403927665105965531897285301855117079153 : Rat) / (315 * 2 ^ 256))
def q11EdgeS002G029082F01AtanH2 : Rat := ((394774126119111046076163144714231844854176685787577724725543 : Rat) / (315 * 2 ^ 192))
def q11EdgeS002G029082F01AtanH3 : Rat := ((3056779978038624058103861746036755351629 : Rat) / (63 * 2 ^ 128))
def q11EdgeS002G029082F01AtanH4 : Rat := ((18410166374083683325 : Rat) / (9 * 2 ^ 64))
def q11EdgeS002G029082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082F01AtanP1 : Rat := ((44706077320505689 : Rat) / (1 * 2 ^ 64))
def q11EdgeS002G029082F01AtanP2 : Rat := ((1998633349387033125468002681364721 : Rat) / (1 * 2 ^ 128))
def q11EdgeS002G029082F01AtanP3 : Rat := ((89351057053037964412391968453243328954164364397769 : Rat) / (1 * 2 ^ 192))
def q11EdgeS002G029082F01AtanP4 : Rat := ((3994535265282030424605897423003435151134218976530818572767023407841 : Rat) / (1 * 2 ^ 256))
def q11EdgeS002G029082F01AtanP5 : Rat := ((178580002429185156312788885404168850154153463380739952537037487930433623566207707449 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G029082F01AtanP6 : Rat := ((7983611396495245365564238228226049963998227394710752627677471105015034306512708957062505966052177361 : Rat) / (1 * 2 ^ 384))
theorem q11EdgeS002G029082F01AtanH6_exact : hsum (-q11EdgeS002G029082F01AtanDown ^ 2) 6 0 = q11EdgeS002G029082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G029082F01AtanDown = N3.frac (211438117) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (211438117 : Int) * (211438117 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (44706077320505689 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanDown) = N3.frac (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F01AtanDown ^ 2) = (q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanDown) := pow_two q11EdgeS002G029082F01AtanDown
  have hBridge8 : (q11EdgeS002G029082F01AtanDown ^ 2) = N3.frac (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F01AtanDown ^ 2)) = N3.frac (-44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G029082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G029082F01AtanH5_exact : hsum (-q11EdgeS002G029082F01AtanDown ^ 2) 5 1 = q11EdgeS002G029082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G029082F01AtanDown = N3.frac (211438117) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (211438117 : Int) * (211438117 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (44706077320505689 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanDown) = N3.frac (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F01AtanDown ^ 2) = (q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanDown) := pow_two q11EdgeS002G029082F01AtanDown
  have hBridge8 : (q11EdgeS002G029082F01AtanDown ^ 2) = N3.frac (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F01AtanDown ^ 2)) = N3.frac (-44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-44706077320505689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082F01AtanDown ^ 2)) * q11EdgeS002G029082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082F01AtanDown ^ 2)) * q11EdgeS002G029082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082F01AtanDown ^ 2)) * q11EdgeS002G029082F01AtanH6)) = q11EdgeS002G029082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082F01AtanDown ^ 2) 5 0 q11EdgeS002G029082F01AtanH6 q11EdgeS002G029082F01AtanH5 q11EdgeS002G029082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6fdc575b296d4716 : q11EdgeS002G029082F01AtanH4 = N3.frac (18410166374083683325) (((9 * 2 ^ 64 : Nat) : Int)) := by simp only [q11EdgeS002G029082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F01AtanH4_exact : hsum (-q11EdgeS002G029082F01AtanDown ^ 2) 4 2 = q11EdgeS002G029082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G029082F01AtanDown = N3.frac (211438117) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (211438117 : Int) * (211438117 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (44706077320505689 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanDown) = N3.frac (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F01AtanDown ^ 2) = (q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanDown) := pow_two q11EdgeS002G029082F01AtanDown
  have hBridge8 : (q11EdgeS002G029082F01AtanDown ^ 2) = N3.frac (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F01AtanDown ^ 2)) = N3.frac (-44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F01AtanH4 = N3.frac (18410166374083683325) (((9 * 2 ^ 64 : Nat) : Int)) := root158SharedFracBridge_6fdc575b296d4716
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-44706077320505689 : Int) * (1 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (-4064188847318699 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082F01AtanDown ^ 2)) * q11EdgeS002G029082F01AtanH5) = N3.frac (-4064188847318699) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 64 : Nat) : Int) + (-4064188847318699 : Int) * 9) * (((9 * 2 ^ 64 : Nat) : Int) : Int) = (18410166374083683325 : Int) * 9 * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082F01AtanDown ^ 2)) * q11EdgeS002G029082F01AtanH5)) = N3.frac (18410166374083683325) (((9 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (18410166374083683325 : Int) * ((9 * 2 ^ 64 : Nat) : Int) = (18410166374083683325 : Int) * ((9 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082F01AtanDown ^ 2)) * q11EdgeS002G029082F01AtanH5)) = q11EdgeS002G029082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082F01AtanDown ^ 2) 4 1 q11EdgeS002G029082F01AtanH5 q11EdgeS002G029082F01AtanH4 q11EdgeS002G029082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_edd746311dc60a9a : q11EdgeS002G029082F01AtanH3 = N3.frac (3056779978038624058103861746036755351629) (((63 * 2 ^ 128 : Nat) : Int)) := by simp only [q11EdgeS002G029082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F01AtanH3_exact : hsum (-q11EdgeS002G029082F01AtanDown ^ 2) 3 3 = q11EdgeS002G029082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G029082F01AtanDown = N3.frac (211438117) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (211438117 : Int) * (211438117 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (44706077320505689 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanDown) = N3.frac (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F01AtanDown ^ 2) = (q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanDown) := pow_two q11EdgeS002G029082F01AtanDown
  have hBridge8 : (q11EdgeS002G029082F01AtanDown ^ 2) = N3.frac (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F01AtanDown ^ 2)) = N3.frac (-44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F01AtanH3 = N3.frac (3056779978038624058103861746036755351629) (((63 * 2 ^ 128 : Nat) : Int)) := root158SharedFracBridge_edd746311dc60a9a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082F01AtanH4 = N3.frac (18410166374083683325) (((9 * 2 ^ 64 : Nat) : Int)) := root158SharedFracBridge_6fdc575b296d4716
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-44706077320505689 : Int) * (18410166374083683325 : Int) * (((9 * 2 ^ 128 : Nat) : Int) : Int) = (-823046321403159009501388692736935925 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * ((9 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082F01AtanDown ^ 2)) * q11EdgeS002G029082F01AtanH4) = N3.frac (-823046321403159009501388692736935925) (((9 * 2 ^ 128 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 128 : Nat) : Int) + (-823046321403159009501388692736935925 : Int) * 7) * (((63 * 2 ^ 128 : Nat) : Int) : Int) = (3056779978038624058103861746036755351629 : Int) * 7 * ((9 * 2 ^ 128 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082F01AtanDown ^ 2)) * q11EdgeS002G029082F01AtanH4)) = N3.frac (3056779978038624058103861746036755351629) (((63 * 2 ^ 128 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (3056779978038624058103861746036755351629 : Int) * ((63 * 2 ^ 128 : Nat) : Int) = (3056779978038624058103861746036755351629 : Int) * ((63 * 2 ^ 128 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082F01AtanDown ^ 2)) * q11EdgeS002G029082F01AtanH4)) = q11EdgeS002G029082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082F01AtanDown ^ 2) 3 2 q11EdgeS002G029082F01AtanH4 q11EdgeS002G029082F01AtanH3 q11EdgeS002G029082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8a03fe63aa7811b0 : q11EdgeS002G029082F01AtanH2 = N3.frac (394774126119111046076163144714231844854176685787577724725543) (((315 * 2 ^ 192 : Nat) : Int)) := by simp only [q11EdgeS002G029082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F01AtanH2_exact : hsum (-q11EdgeS002G029082F01AtanDown ^ 2) 2 4 = q11EdgeS002G029082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G029082F01AtanDown = N3.frac (211438117) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (211438117 : Int) * (211438117 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (44706077320505689 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanDown) = N3.frac (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F01AtanDown ^ 2) = (q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanDown) := pow_two q11EdgeS002G029082F01AtanDown
  have hBridge8 : (q11EdgeS002G029082F01AtanDown ^ 2) = N3.frac (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F01AtanDown ^ 2)) = N3.frac (-44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F01AtanH2 = N3.frac (394774126119111046076163144714231844854176685787577724725543) (((315 * 2 ^ 192 : Nat) : Int)) := root158SharedFracBridge_8a03fe63aa7811b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082F01AtanH3 = N3.frac (3056779978038624058103861746036755351629) (((63 * 2 ^ 128 : Nat) : Int)) := root158SharedFracBridge_edd746311dc60a9a
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-44706077320505689 : Int) * (3056779978038624058103861746036755351629 : Int) * (((63 * 2 ^ 192 : Nat) : Int) : Int) = (-136656642049968409098317789570227872054341442731289917381 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * ((63 * 2 ^ 128 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082F01AtanDown ^ 2)) * q11EdgeS002G029082F01AtanH3) = N3.frac (-136656642049968409098317789570227872054341442731289917381) (((63 * 2 ^ 192 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 192 : Nat) : Int) + (-136656642049968409098317789570227872054341442731289917381 : Int) * 5) * (((315 * 2 ^ 192 : Nat) : Int) : Int) = (394774126119111046076163144714231844854176685787577724725543 : Int) * 5 * ((63 * 2 ^ 192 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082F01AtanDown ^ 2)) * q11EdgeS002G029082F01AtanH3)) = N3.frac (394774126119111046076163144714231844854176685787577724725543) (((315 * 2 ^ 192 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (394774126119111046076163144714231844854176685787577724725543 : Int) * ((315 * 2 ^ 192 : Nat) : Int) = (394774126119111046076163144714231844854176685787577724725543 : Int) * ((315 * 2 ^ 192 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082F01AtanDown ^ 2)) * q11EdgeS002G029082F01AtanH3)) = q11EdgeS002G029082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082F01AtanDown ^ 2) 2 3 q11EdgeS002G029082F01AtanH3 q11EdgeS002G029082F01AtanH2 q11EdgeS002G029082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1f684fad6a004a87 : q11EdgeS002G029082F01AtanH1 = N3.frac (12140520567311784476586343346609922317568403927665105965531897285301855117079153) (((315 * 2 ^ 256 : Nat) : Int)) := by simp only [q11EdgeS002G029082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F01AtanH1_exact : hsum (-q11EdgeS002G029082F01AtanDown ^ 2) 1 5 = q11EdgeS002G029082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G029082F01AtanDown = N3.frac (211438117) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (211438117 : Int) * (211438117 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (44706077320505689 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanDown) = N3.frac (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F01AtanDown ^ 2) = (q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanDown) := pow_two q11EdgeS002G029082F01AtanDown
  have hBridge8 : (q11EdgeS002G029082F01AtanDown ^ 2) = N3.frac (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F01AtanDown ^ 2)) = N3.frac (-44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F01AtanH1 = N3.frac (12140520567311784476586343346609922317568403927665105965531897285301855117079153) (((315 * 2 ^ 256 : Nat) : Int)) := root158SharedFracBridge_1f684fad6a004a87
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082F01AtanH2 = N3.frac (394774126119111046076163144714231844854176685787577724725543) (((315 * 2 ^ 192 : Nat) : Int)) := root158SharedFracBridge_8a03fe63aa7811b0
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-44706077320505689 : Int) * (394774126119111046076163144714231844854176685787577724725543 : Int) * (((315 * 2 ^ 256 : Nat) : Int) : Int) = (-17648802606416042888610079302308007024944462227153258611149035529023495114127 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * ((315 * 2 ^ 192 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082F01AtanDown ^ 2)) * q11EdgeS002G029082F01AtanH2) = N3.frac (-17648802606416042888610079302308007024944462227153258611149035529023495114127) (((315 * 2 ^ 256 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 256 : Nat) : Int) + (-17648802606416042888610079302308007024944462227153258611149035529023495114127 : Int) * 3) * (((315 * 2 ^ 256 : Nat) : Int) : Int) = (12140520567311784476586343346609922317568403927665105965531897285301855117079153 : Int) * 3 * ((315 * 2 ^ 256 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082F01AtanDown ^ 2)) * q11EdgeS002G029082F01AtanH2)) = N3.frac (12140520567311784476586343346609922317568403927665105965531897285301855117079153) (((315 * 2 ^ 256 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (12140520567311784476586343346609922317568403927665105965531897285301855117079153 : Int) * ((315 * 2 ^ 256 : Nat) : Int) = (12140520567311784476586343346609922317568403927665105965531897285301855117079153 : Int) * ((315 * 2 ^ 256 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082F01AtanDown ^ 2)) * q11EdgeS002G029082F01AtanH2)) = q11EdgeS002G029082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082F01AtanDown ^ 2) 1 4 q11EdgeS002G029082F01AtanH2 q11EdgeS002G029082F01AtanH1 q11EdgeS002G029082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d263dc7ada9ad0d7 : q11EdgeS002G029082F01AtanH0 = N3.frac (672293161263893245725369229319119124881462914056959585770343267169265606926891887980842646785220023) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G029082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F01AtanH0_exact : hsum (-q11EdgeS002G029082F01AtanDown ^ 2) 0 6 = q11EdgeS002G029082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G029082F01AtanDown = N3.frac (211438117) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (211438117 : Int) * (211438117 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (44706077320505689 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanDown) = N3.frac (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F01AtanDown ^ 2) = (q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanDown) := pow_two q11EdgeS002G029082F01AtanDown
  have hBridge8 : (q11EdgeS002G029082F01AtanDown ^ 2) = N3.frac (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F01AtanDown ^ 2)) = N3.frac (-44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F01AtanH0 = N3.frac (672293161263893245725369229319119124881462914056959585770343267169265606926891887980842646785220023) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d263dc7ada9ad0d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082F01AtanH1 = N3.frac (12140520567311784476586343346609922317568403927665105965531897285301855117079153) (((315 * 2 ^ 256 : Nat) : Int)) := root158SharedFracBridge_1f684fad6a004a87
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-44706077320505689 : Int) * (12140520567311784476586343346609922317568403927665105965531897285301855117079153 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-542755051193430229062608124289791218389010485386036762974839294733606694009885276390410599801417 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * ((315 * 2 ^ 256 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082F01AtanDown ^ 2)) * q11EdgeS002G029082F01AtanH1) = N3.frac (-542755051193430229062608124289791218389010485386036762974839294733606694009885276390410599801417) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-542755051193430229062608124289791218389010485386036762974839294733606694009885276390410599801417 : Int) * 1) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (672293161263893245725369229319119124881462914056959585770343267169265606926891887980842646785220023 : Int) * 1 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082F01AtanDown ^ 2)) * q11EdgeS002G029082F01AtanH1)) = N3.frac (672293161263893245725369229319119124881462914056959585770343267169265606926891887980842646785220023) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (672293161263893245725369229319119124881462914056959585770343267169265606926891887980842646785220023 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (672293161263893245725369229319119124881462914056959585770343267169265606926891887980842646785220023 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082F01AtanDown ^ 2)) * q11EdgeS002G029082F01AtanH1)) = q11EdgeS002G029082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082F01AtanDown ^ 2) 0 5 q11EdgeS002G029082F01AtanH1 q11EdgeS002G029082F01AtanH0 q11EdgeS002G029082F01AtanH1_exact hBridge33
theorem q11EdgeS002G029082F01AtanP0_exact : (q11EdgeS002G029082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G029082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G029082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_80157890121748b2 : q11EdgeS002G029082F01AtanP1 = N3.frac (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := by simp only [q11EdgeS002G029082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F01AtanP1_exact : (q11EdgeS002G029082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G029082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G029082F01AtanP1 = N3.frac (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := root158SharedFracBridge_80157890121748b2
  have hBridge2 : q11EdgeS002G029082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082F01AtanDown = N3.frac (211438117) (4294967296) := rfl
  have hInt4 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (211438117 : Int) * (211438117 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (44706077320505689 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanDown) = N3.frac (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F01AtanDown ^ 2) = (q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanDown) := pow_two q11EdgeS002G029082F01AtanDown
  have hBridge10 : (q11EdgeS002G029082F01AtanDown ^ 2) = N3.frac (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (44706077320505689 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (44706077320505689 : Int) * 1 * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F01AtanP0 * (q11EdgeS002G029082F01AtanDown ^ 2)) = N3.frac (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44706077320505689 : Int) * ((1 * 2 ^ 64 : Nat) : Int) = (44706077320505689 : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082F01AtanP0 * (q11EdgeS002G029082F01AtanDown ^ 2)) = q11EdgeS002G029082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F01AtanDown ^ 2) 0 q11EdgeS002G029082F01AtanP0 q11EdgeS002G029082F01AtanP1 q11EdgeS002G029082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5aee90dbcedbe7e0 : q11EdgeS002G029082F01AtanP2 = N3.frac (1998633349387033125468002681364721) (((1 * 2 ^ 128 : Nat) : Int)) := by simp only [q11EdgeS002G029082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F01AtanP2_exact : (q11EdgeS002G029082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G029082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G029082F01AtanP2 = N3.frac (1998633349387033125468002681364721) (((1 * 2 ^ 128 : Nat) : Int)) := root158SharedFracBridge_5aee90dbcedbe7e0
  have hBridge2 : q11EdgeS002G029082F01AtanP1 = N3.frac (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := root158SharedFracBridge_80157890121748b2
  have hBridge3 : q11EdgeS002G029082F01AtanDown = N3.frac (211438117) (4294967296) := rfl
  have hInt4 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (211438117 : Int) * (211438117 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (44706077320505689 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanDown) = N3.frac (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F01AtanDown ^ 2) = (q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanDown) := pow_two q11EdgeS002G029082F01AtanDown
  have hBridge10 : (q11EdgeS002G029082F01AtanDown ^ 2) = N3.frac (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44706077320505689 : Int) * (44706077320505689 : Int) * (((1 * 2 ^ 128 : Nat) : Int) : Int) = (1998633349387033125468002681364721 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F01AtanP1 * (q11EdgeS002G029082F01AtanDown ^ 2)) = N3.frac (1998633349387033125468002681364721) (((1 * 2 ^ 128 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1998633349387033125468002681364721 : Int) * ((1 * 2 ^ 128 : Nat) : Int) = (1998633349387033125468002681364721 : Int) * ((1 * 2 ^ 128 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082F01AtanP1 * (q11EdgeS002G029082F01AtanDown ^ 2)) = q11EdgeS002G029082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F01AtanDown ^ 2) 1 q11EdgeS002G029082F01AtanP1 q11EdgeS002G029082F01AtanP2 q11EdgeS002G029082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cc643e728480473e : q11EdgeS002G029082F01AtanP3 = N3.frac (89351057053037964412391968453243328954164364397769) (((1 * 2 ^ 192 : Nat) : Int)) := by simp only [q11EdgeS002G029082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F01AtanP3_exact : (q11EdgeS002G029082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G029082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G029082F01AtanP3 = N3.frac (89351057053037964412391968453243328954164364397769) (((1 * 2 ^ 192 : Nat) : Int)) := root158SharedFracBridge_cc643e728480473e
  have hBridge2 : q11EdgeS002G029082F01AtanP2 = N3.frac (1998633349387033125468002681364721) (((1 * 2 ^ 128 : Nat) : Int)) := root158SharedFracBridge_5aee90dbcedbe7e0
  have hBridge3 : q11EdgeS002G029082F01AtanDown = N3.frac (211438117) (4294967296) := rfl
  have hInt4 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (211438117 : Int) * (211438117 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (44706077320505689 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanDown) = N3.frac (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F01AtanDown ^ 2) = (q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanDown) := pow_two q11EdgeS002G029082F01AtanDown
  have hBridge10 : (q11EdgeS002G029082F01AtanDown ^ 2) = N3.frac (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1998633349387033125468002681364721 : Int) * (44706077320505689 : Int) * (((1 * 2 ^ 192 : Nat) : Int) : Int) = (89351057053037964412391968453243328954164364397769 : Int) * ((1 * 2 ^ 128 : Nat) : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F01AtanP2 * (q11EdgeS002G029082F01AtanDown ^ 2)) = N3.frac (89351057053037964412391968453243328954164364397769) (((1 * 2 ^ 192 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89351057053037964412391968453243328954164364397769 : Int) * ((1 * 2 ^ 192 : Nat) : Int) = (89351057053037964412391968453243328954164364397769 : Int) * ((1 * 2 ^ 192 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082F01AtanP2 * (q11EdgeS002G029082F01AtanDown ^ 2)) = q11EdgeS002G029082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F01AtanDown ^ 2) 2 q11EdgeS002G029082F01AtanP2 q11EdgeS002G029082F01AtanP3 q11EdgeS002G029082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_85e258db1b1c92ef : q11EdgeS002G029082F01AtanP4 = N3.frac (3994535265282030424605897423003435151134218976530818572767023407841) (((1 * 2 ^ 256 : Nat) : Int)) := by simp only [q11EdgeS002G029082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F01AtanP4_exact : (q11EdgeS002G029082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G029082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G029082F01AtanP4 = N3.frac (3994535265282030424605897423003435151134218976530818572767023407841) (((1 * 2 ^ 256 : Nat) : Int)) := root158SharedFracBridge_85e258db1b1c92ef
  have hBridge2 : q11EdgeS002G029082F01AtanP3 = N3.frac (89351057053037964412391968453243328954164364397769) (((1 * 2 ^ 192 : Nat) : Int)) := root158SharedFracBridge_cc643e728480473e
  have hBridge3 : q11EdgeS002G029082F01AtanDown = N3.frac (211438117) (4294967296) := rfl
  have hInt4 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (211438117 : Int) * (211438117 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (44706077320505689 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanDown) = N3.frac (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F01AtanDown ^ 2) = (q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanDown) := pow_two q11EdgeS002G029082F01AtanDown
  have hBridge10 : (q11EdgeS002G029082F01AtanDown ^ 2) = N3.frac (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (89351057053037964412391968453243328954164364397769 : Int) * (44706077320505689 : Int) * (((1 * 2 ^ 256 : Nat) : Int) : Int) = (3994535265282030424605897423003435151134218976530818572767023407841 : Int) * ((1 * 2 ^ 192 : Nat) : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F01AtanP3 * (q11EdgeS002G029082F01AtanDown ^ 2)) = N3.frac (3994535265282030424605897423003435151134218976530818572767023407841) (((1 * 2 ^ 256 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3994535265282030424605897423003435151134218976530818572767023407841 : Int) * ((1 * 2 ^ 256 : Nat) : Int) = (3994535265282030424605897423003435151134218976530818572767023407841 : Int) * ((1 * 2 ^ 256 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082F01AtanP3 * (q11EdgeS002G029082F01AtanDown ^ 2)) = q11EdgeS002G029082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F01AtanDown ^ 2) 3 q11EdgeS002G029082F01AtanP3 q11EdgeS002G029082F01AtanP4 q11EdgeS002G029082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b285c2f2cfebda01 : q11EdgeS002G029082F01AtanP5 = N3.frac (178580002429185156312788885404168850154153463380739952537037487930433623566207707449) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G029082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F01AtanP5_exact : (q11EdgeS002G029082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G029082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G029082F01AtanP5 = N3.frac (178580002429185156312788885404168850154153463380739952537037487930433623566207707449) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b285c2f2cfebda01
  have hBridge2 : q11EdgeS002G029082F01AtanP4 = N3.frac (3994535265282030424605897423003435151134218976530818572767023407841) (((1 * 2 ^ 256 : Nat) : Int)) := root158SharedFracBridge_85e258db1b1c92ef
  have hBridge3 : q11EdgeS002G029082F01AtanDown = N3.frac (211438117) (4294967296) := rfl
  have hInt4 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (211438117 : Int) * (211438117 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (44706077320505689 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanDown) = N3.frac (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F01AtanDown ^ 2) = (q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanDown) := pow_two q11EdgeS002G029082F01AtanDown
  have hBridge10 : (q11EdgeS002G029082F01AtanDown ^ 2) = N3.frac (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3994535265282030424605897423003435151134218976530818572767023407841 : Int) * (44706077320505689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (178580002429185156312788885404168850154153463380739952537037487930433623566207707449 : Int) * ((1 * 2 ^ 256 : Nat) : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F01AtanP4 * (q11EdgeS002G029082F01AtanDown ^ 2)) = N3.frac (178580002429185156312788885404168850154153463380739952537037487930433623566207707449) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (178580002429185156312788885404168850154153463380739952537037487930433623566207707449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (178580002429185156312788885404168850154153463380739952537037487930433623566207707449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082F01AtanP4 * (q11EdgeS002G029082F01AtanDown ^ 2)) = q11EdgeS002G029082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F01AtanDown ^ 2) 4 q11EdgeS002G029082F01AtanP4 q11EdgeS002G029082F01AtanP5 q11EdgeS002G029082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d9b85f64ace60048 : q11EdgeS002G029082F01AtanP6 = N3.frac (7983611396495245365564238228226049963998227394710752627677471105015034306512708957062505966052177361) (((1 * 2 ^ 384 : Nat) : Int)) := by simp only [q11EdgeS002G029082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F01AtanP6_exact : (q11EdgeS002G029082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G029082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G029082F01AtanP6 = N3.frac (7983611396495245365564238228226049963998227394710752627677471105015034306512708957062505966052177361) (((1 * 2 ^ 384 : Nat) : Int)) := root158SharedFracBridge_d9b85f64ace60048
  have hBridge2 : q11EdgeS002G029082F01AtanP5 = N3.frac (178580002429185156312788885404168850154153463380739952537037487930433623566207707449) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b285c2f2cfebda01
  have hBridge3 : q11EdgeS002G029082F01AtanDown = N3.frac (211438117) (4294967296) := rfl
  have hInt4 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (211438117 : Int) * (211438117 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (44706077320505689 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanDown) = N3.frac (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F01AtanDown ^ 2) = (q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanDown) := pow_two q11EdgeS002G029082F01AtanDown
  have hBridge10 : (q11EdgeS002G029082F01AtanDown ^ 2) = N3.frac (44706077320505689) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 384 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 384 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (178580002429185156312788885404168850154153463380739952537037487930433623566207707449 : Int) * (44706077320505689 : Int) * (((1 * 2 ^ 384 : Nat) : Int) : Int) = (7983611396495245365564238228226049963998227394710752627677471105015034306512708957062505966052177361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F01AtanP5 * (q11EdgeS002G029082F01AtanDown ^ 2)) = N3.frac (7983611396495245365564238228226049963998227394710752627677471105015034306512708957062505966052177361) (((1 * 2 ^ 384 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 384 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 384 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 384 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 384 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7983611396495245365564238228226049963998227394710752627677471105015034306512708957062505966052177361 : Int) * ((1 * 2 ^ 384 : Nat) : Int) = (7983611396495245365564238228226049963998227394710752627677471105015034306512708957062505966052177361 : Int) * ((1 * 2 ^ 384 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082F01AtanP5 * (q11EdgeS002G029082F01AtanDown ^ 2)) = q11EdgeS002G029082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F01AtanDown ^ 2) 5 q11EdgeS002G029082F01AtanP5 q11EdgeS002G029082F01AtanP6 q11EdgeS002G029082F01AtanP5_exact hBridge19
def q11EdgeS002G029082F01AtanSeries : QI := ⟨((34088277040225179556032252112146801313459636585996011157345930699581121545764432559396309072783416559659975246252986097829884873 : Rat) / (4095 * 2 ^ 416)), ((34088277040855458804552908250466743105225422535671181376434737346155343574034995245651104121039345606468546793207302369501826103 : Rat) / (4095 * 2 ^ 416))⟩
def q11EdgeS002G029082F01AtanShifted : QI := ⟨((34088277040225179556032252112146801313459636585996011157345930699581121545764432559396309072783416559659975246252986097829884873 : Rat) / (4095 * 2 ^ 416)), ((34088277040855458804552908250466743105225422535671181376434737346155343574034995245651104121039345606468546793207302369501826103 : Rat) / (4095 * 2 ^ 416))⟩
def q11EdgeS002G029082F01AtanPositive : QI := ⟨((20112433229763985588882741710942679256971422942791566145065096117990395049725586639193936276407955143877612604434502736133311720172065255337957 : Rat) / (78105926513671875 * 2 ^ 416)), ((20112433229776007211578390802745865842360219658113292808682294540094273041731373111735080083697082085502938442759910296648316361265326257590299 : Rat) / (78105926513671875 * 2 ^ 416))⟩
def q11EdgeS002G029082F01AtanValue : QI := ⟨((836512165833 : Rat) / 549755813888), ((418256082917 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_da4b0e49b75de7ea : q11EdgeS002G029082F01AtanSeries.lo = N3.frac (34088277040225179556032252112146801313459636585996011157345930699581121545764432559396309072783416559659975246252986097829884873) (((4095 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS002G029082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_32003e57ed30af85 : q11EdgeS002G029082F01AtanSeries.hi = N3.frac (34088277040855458804552908250466743105225422535671181376434737346155343574034995245651104121039345606468546793207302369501826103) (((4095 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS002G029082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F01AtanSeries_exact : atser q11EdgeS002G029082F01AtanRatio = q11EdgeS002G029082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G029082F01AtanRatio q11EdgeS002G029082F01AtanDown q11EdgeS002G029082F01AtanUp q11EdgeS002G029082F01AtanH0 q11EdgeS002G029082F01AtanP6 q11EdgeS002G029082F01AtanSeries
    q11EdgeS002G029082F01AtanDown_exact q11EdgeS002G029082F01AtanUp_exact q11EdgeS002G029082F01AtanH0_exact q11EdgeS002G029082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F01AtanDown = N3.frac (211438117) (4294967296) := rfl
  have hBridge5 : q11EdgeS002G029082F01AtanUp = N3.frac (54128157953) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G029082F01AtanH0 = N3.frac (672293161263893245725369229319119124881462914056959585770343267169265606926891887980842646785220023) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d263dc7ada9ad0d7
  have hBridge7 : q11EdgeS002G029082F01AtanP6 = N3.frac (7983611396495245365564238228226049963998227394710752627677471105015034306512708957062505966052177361) (((1 * 2 ^ 384 : Nat) : Int)) := root158SharedFracBridge_d9b85f64ace60048
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (4294967296 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4294967295 rfl
  have hInt10 : (0 : Int) * 4294967296 ≤ (211438117 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211438117 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G029082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 352 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 352 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (211438117 : Int) * (672293161263893245725369229319119124881462914056959585770343267169265606926891887980842646785220023 : Int) * (((315 * 2 ^ 352 : Nat) : Int) : Int) = (142148400089614927965190368976975739863624366753536365560381374853897440201484177457244301309563025093816691 : Int) * 4294967296 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanH0) = N3.frac (142148400089614927965190368976975739863624366753536365560381374853897440201484177457244301309563025093816691) (((315 * 2 ^ 352 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 384 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 384 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (211438117 : Int) * (7983611396495245365564238228226049963998227394710752627677471105015034306512708957062505966052177361 : Int) * (((1 * 2 ^ 416 : Nat) : Int) : Int) = (1688039760534695079547879173515532254735702991675457295248926573766288110459448018450330112763338304959869237 : Int) * 4294967296 * ((1 * 2 ^ 384 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanP6) = N3.frac (1688039760534695079547879173515532254735702991675457295248926573766288110459448018450330112763338304959869237) (((1 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1688039760534695079547879173515532254735702991675457295248926573766288110459448018450330112763338304959869237 : Int) * 1 * (((13 * 2 ^ 416 : Nat) : Int) : Int) = (1688039760534695079547879173515532254735702991675457295248926573766288110459448018450330112763338304959869237 : Int) * ((1 * 2 ^ 416 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanP6) / (13 : Rat)) = N3.frac (1688039760534695079547879173515532254735702991675457295248926573766288110459448018450330112763338304959869237) (((13 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 352 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 352 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((142148400089614927965190368976975739863624366753536365560381374853897440201484177457244301309563025093816691 : Int) * ((13 * 2 ^ 416 : Nat) : Int) - (1688039760534695079547879173515532254735702991675457295248926573766288110459448018450330112763338304959869237 : Int) * ((315 * 2 ^ 352 : Nat) : Int)) * (((4095 * 2 ^ 416 : Nat) : Int) : Int) = (34088277040225179556032252112146801313459636585996011157345930699581121545764432559396309072783416559659975246252986097829884873 : Int) * ((315 * 2 ^ 352 : Nat) : Int) * ((13 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanH0) - ((q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanP6) / (13 : Rat))) = N3.frac (34088277040225179556032252112146801313459636585996011157345930699581121545764432559396309072783416559659975246252986097829884873) (((4095 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 352 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 352 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((142148400089614927965190368976975739863624366753536365560381374853897440201484177457244301309563025093816691 : Int) * ((13 * 2 ^ 416 : Nat) : Int) + (1688039760534695079547879173515532254735702991675457295248926573766288110459448018450330112763338304959869237 : Int) * ((315 * 2 ^ 352 : Nat) : Int)) * (((4095 * 2 ^ 416 : Nat) : Int) : Int) = (34088277040225180619497301249004701428623515900781331640838815455119217552588174032157818662235668183367946287156118222547504183 : Int) * ((315 * 2 ^ 352 : Nat) : Int) * ((13 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanH0) + ((q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanP6) / (13 : Rat))) = N3.frac (34088277040225180619497301249004701428623515900781331640838815455119217552588174032157818662235668183367946287156118222547504183) (((4095 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((54128157953 : Int) * 4294967296 - (211438117 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 4294967296 := rfl
  have hBridge43 : (q11EdgeS002G029082F01AtanUp - q11EdgeS002G029082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((34088277040225180619497301249004701428623515900781331640838815455119217552588174032157818662235668183367946287156118222547504183 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 416 : Nat) : Int)) * (((4095 * 2 ^ 416 : Nat) : Int) : Int) = (34088277040855458804552908250466743105225422535671181376434737346155343574034995245651104121039345606468546793207302369501826103 : Int) * ((4095 * 2 ^ 416 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanH0) + ((q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G029082F01AtanUp - q11EdgeS002G029082F01AtanDown)) = N3.frac (34088277040855458804552908250466743105225422535671181376434737346155343574034995245651104121039345606468546793207302369501826103) (((4095 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G029082F01AtanSeries.lo = N3.frac (34088277040225179556032252112146801313459636585996011157345930699581121545764432559396309072783416559659975246252986097829884873) (((4095 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_da4b0e49b75de7ea
  have hBridge52 : q11EdgeS002G029082F01AtanSeries.hi = N3.frac (34088277040855458804552908250466743105225422535671181376434737346155343574034995245651104121039345606468546793207302369501826103) (((4095 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_32003e57ed30af85
  have hInt53 : (((4095 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (34088277040225179556032252112146801313459636585996011157345930699581121545764432559396309072783416559659975246252986097829884873 : Int) * ((4095 * 2 ^ 416 : Nat) : Int) = (34088277040225179556032252112146801313459636585996011157345930699581121545764432559396309072783416559659975246252986097829884873 : Int) * ((4095 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanH0) - ((q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanP6) / (13 : Rat))) = q11EdgeS002G029082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (34088277040855458804552908250466743105225422535671181376434737346155343574034995245651104121039345606468546793207302369501826103 : Int) * ((4095 * 2 ^ 416 : Nat) : Int) = (34088277040855458804552908250466743105225422535671181376434737346155343574034995245651104121039345606468546793207302369501826103 : Int) * ((4095 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanH0) + ((q11EdgeS002G029082F01AtanDown * q11EdgeS002G029082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G029082F01AtanUp - q11EdgeS002G029082F01AtanDown)) = q11EdgeS002G029082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_feedefd8c568c41e : q11EdgeS002G029082F01AtanShifted.lo = N3.frac (34088277040225179556032252112146801313459636585996011157345930699581121545764432559396309072783416559659975246252986097829884873) (((4095 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS002G029082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_106f0a769f8b602c : q11EdgeS002G029082F01AtanShifted.hi = N3.frac (34088277040855458804552908250466743105225422535671181376434737346155343574034995245651104121039345606468546793207302369501826103) (((4095 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS002G029082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F01AtanShifted_exact : atanS q11EdgeS002G029082F01AtanReduced = q11EdgeS002G029082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G029082F01AtanReduced q11EdgeS002G029082F01AtanRatio q11EdgeS002G029082F01AtanIndex q11EdgeS002G029082F01AtanSeries q11EdgeS002G029082F01AtanShifted
    q11EdgeS002G029082F01AtanIndex_exact q11EdgeS002G029082F01AtanRatio_exact q11EdgeS002G029082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F01AtanSeries.lo = N3.frac (34088277040225179556032252112146801313459636585996011157345930699581121545764432559396309072783416559659975246252986097829884873) (((4095 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_da4b0e49b75de7ea
  have hBridge5 : q11EdgeS002G029082F01AtanSeries.hi = N3.frac (34088277040855458804552908250466743105225422535671181376434737346155343574034995245651104121039345606468546793207302369501826103) (((4095 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_32003e57ed30af85
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 416 : Nat) : Int) + (34088277040225179556032252112146801313459636585996011157345930699581121545764432559396309072783416559659975246252986097829884873 : Int) * 1) * (((4095 * 2 ^ 416 : Nat) : Int) : Int) = (34088277040225179556032252112146801313459636585996011157345930699581121545764432559396309072783416559659975246252986097829884873 : Int) * 1 * ((4095 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G029082F01AtanSeries.lo) = N3.frac (34088277040225179556032252112146801313459636585996011157345930699581121545764432559396309072783416559659975246252986097829884873) (((4095 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 416 : Nat) : Int) + (34088277040855458804552908250466743105225422535671181376434737346155343574034995245651104121039345606468546793207302369501826103 : Int) * 1) * (((4095 * 2 ^ 416 : Nat) : Int) : Int) = (34088277040855458804552908250466743105225422535671181376434737346155343574034995245651104121039345606468546793207302369501826103 : Int) * 1 * ((4095 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G029082F01AtanSeries.hi) = N3.frac (34088277040855458804552908250466743105225422535671181376434737346155343574034995245651104121039345606468546793207302369501826103) (((4095 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G029082F01AtanShifted.lo = N3.frac (34088277040225179556032252112146801313459636585996011157345930699581121545764432559396309072783416559659975246252986097829884873) (((4095 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_feedefd8c568c41e
  have hBridge17 : q11EdgeS002G029082F01AtanShifted.hi = N3.frac (34088277040855458804552908250466743105225422535671181376434737346155343574034995245651104121039345606468546793207302369501826103) (((4095 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_106f0a769f8b602c
  have hInt18 : (((4095 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (34088277040225179556032252112146801313459636585996011157345930699581121545764432559396309072783416559659975246252986097829884873 : Int) * ((4095 * 2 ^ 416 : Nat) : Int) = (34088277040225179556032252112146801313459636585996011157345930699581121545764432559396309072783416559659975246252986097829884873 : Int) * ((4095 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G029082F01AtanSeries.lo) = q11EdgeS002G029082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (34088277040855458804552908250466743105225422535671181376434737346155343574034995245651104121039345606468546793207302369501826103 : Int) * ((4095 * 2 ^ 416 : Nat) : Int) = (34088277040855458804552908250466743105225422535671181376434737346155343574034995245651104121039345606468546793207302369501826103 : Int) * ((4095 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G029082F01AtanSeries.hi) = q11EdgeS002G029082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G029082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c9d6e436e5832d9a : q11EdgeS002G029082F01AtanPositive.lo = N3.frac (20112433229763985588882741710942679256971422942791566145065096117990395049725586639193936276407955143877612604434502736133311720172065255337957) (((78105926513671875 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS002G029082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_174957b9f3883098 : q11EdgeS002G029082F01AtanPositive.hi = N3.frac (20112433229776007211578390802745865842360219658113292808682294540094273041731373111735080083697082085502938442759910296648316361265326257590299) (((78105926513671875 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS002G029082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F01AtanPositive_exact : atanP q11EdgeS002G029082F01AtanMagnitude = q11EdgeS002G029082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G029082F01AtanMagnitude q11EdgeS002G029082F01AtanReduced q11EdgeS002G029082F01AtanShifted q11EdgeS002G029082F01AtanPositive
    q11EdgeS002G029082F01AtanReduced_exact q11EdgeS002G029082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F01AtanMagnitude = N3.frac (76483707803161608661) (3765237321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt7 : (1 : Int) * 3765237321875000000 < (76483707803161608661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72718470481286608660 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G029082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G029082F01AtanShifted.lo = N3.frac (34088277040225179556032252112146801313459636585996011157345930699581121545764432559396309072783416559659975246252986097829884873) (((4095 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_feedefd8c568c41e
  have hBridge24 : q11EdgeS002G029082F01AtanShifted.hi = N3.frac (34088277040855458804552908250466743105225422535671181376434737346155343574034995245651104121039345606468546793207302369501826103) (((4095 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_106f0a769f8b602c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 416 : Nat) : Int) - (34088277040855458804552908250466743105225422535671181376434737346155343574034995245651104121039345606468546793207302369501826103 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 416 : Nat) : Int) : Int) = (20112433229763985588882741710942679256971422942791566145065096117990395049725586639193936276407955143877612604434502736133311720172065255337957 : Int) * 100000000000000000000 * ((4095 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082F01AtanShifted.hi) = N3.frac (20112433229763985588882741710942679256971422942791566145065096117990395049725586639193936276407955143877612604434502736133311720172065255337957) (((78105926513671875 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 416 : Nat) : Int) - (34088277040225179556032252112146801313459636585996011157345930699581121545764432559396309072783416559659975246252986097829884873 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 416 : Nat) : Int) : Int) = (20112433229776007211578390802745865842360219658113292808682294540094273041731373111735080083697082085502938442759910296648316361265326257590299 : Int) * 200000000000000000000 * ((4095 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082F01AtanShifted.lo) = N3.frac (20112433229776007211578390802745865842360219658113292808682294540094273041731373111735080083697082085502938442759910296648316361265326257590299) (((78105926513671875 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G029082F01AtanPositive.lo = N3.frac (20112433229763985588882741710942679256971422942791566145065096117990395049725586639193936276407955143877612604434502736133311720172065255337957) (((78105926513671875 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_c9d6e436e5832d9a
  have hBridge46 : q11EdgeS002G029082F01AtanPositive.hi = N3.frac (20112433229776007211578390802745865842360219658113292808682294540094273041731373111735080083697082085502938442759910296648316361265326257590299) (((78105926513671875 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_174957b9f3883098
  have hInt47 : (((78105926513671875 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (20112433229763985588882741710942679256971422942791566145065096117990395049725586639193936276407955143877612604434502736133311720172065255337957 : Int) * ((78105926513671875 * 2 ^ 416 : Nat) : Int) = (20112433229763985588882741710942679256971422942791566145065096117990395049725586639193936276407955143877612604434502736133311720172065255337957 : Int) * ((78105926513671875 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082F01AtanShifted.hi) = q11EdgeS002G029082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (20112433229776007211578390802745865842360219658113292808682294540094273041731373111735080083697082085502938442759910296648316361265326257590299 : Int) * ((78105926513671875 * 2 ^ 416 : Nat) : Int) = (20112433229776007211578390802745865842360219658113292808682294540094273041731373111735080083697082085502938442759910296648316361265326257590299 : Int) * ((78105926513671875 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082F01AtanShifted.lo) = q11EdgeS002G029082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G029082F01AtanValue_exact : atanI q11EdgeS002G029082F01AtanArgument = q11EdgeS002G029082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G029082F01AtanArgument q11EdgeS002G029082F01AtanMagnitude q11EdgeS002G029082F01AtanPositive q11EdgeS002G029082F01AtanValue
    q11EdgeS002G029082F01AtanMagnitude_exact q11EdgeS002G029082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F01AtanArgument = N3.frac (76483707803161608661) (3765237321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt7 : (0 : Int) * 3765237321875000000 ≤ (76483707803161608661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76483707803161608661 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G029082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082F01AtanPositive.lo = N3.frac (20112433229763985588882741710942679256971422942791566145065096117990395049725586639193936276407955143877612604434502736133311720172065255337957) (((78105926513671875 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_c9d6e436e5832d9a
  have hBridge10 : q11EdgeS002G029082F01AtanPositive.hi = N3.frac (20112433229776007211578390802745865842360219658113292808682294540094273041731373111735080083697082085502938442759910296648316361265326257590299) (((78105926513671875 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_174957b9f3883098
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 416) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1673024331666 : Int) * ((78105926513671875 * 2 ^ 416 : Nat) : Int) ≤ (20112433229763985588882741710942679256971422942791566145065096117990395049725586639193936276407955143877612604434502736133311720172065255337957 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6997671420791152966182307364474092477406115172928413930884818130862465779340663851101769491532049950481263655067420869151683700330174068293632 rfl
  have hInt13 : (20112433229763985588882741710942679256971422942791566145065096117990395049725586639193936276407955143877612604434502736133311720172065255337957 : Int) * 1099511627776 < ((1673024331666 : Int)+1) * ((78105926513671875 * 2 ^ 416 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6220220142666210377118928897216324554319066354116173925417119450429974235858042013908727660570655574181265706468080362566716299669825931706367 rfl
  have hBridge14 : (rdn q11EdgeS002G029082F01AtanPositive.lo) = N3.frac (1673024331666) 1099511627776 := root129_rdn_cert (1673024331666 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 416) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1673024331668 : Int)-1) * ((78105926513671875 * 2 ^ 416 : Nat) : Int) < (20112433229776007211578390802745865842360219658113292808682294540094273041731373111735080083697082085502938442759910296648316361265326257590299 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6997693795935827584298812627466769743034697098571259310796510101954625398936112671461289791787888029379407134001897438079348510823928796545023 rfl
  have hInt17 : (20112433229776007211578390802745865842360219658113292808682294540094273041731373111735080083697082085502938442759910296648316361265326257590299 : Int) * 1099511627776 ≤ (1673024331668 : Int) * ((78105926513671875 * 2 ^ 416 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6220197767521535759002423634223647288690484428473328545505427479337814616262593193549207360314817495283122227533603793639051489176071203454976 rfl
  have hBridge18 : (rup q11EdgeS002G029082F01AtanPositive.hi) = N3.frac (1673024331668) 1099511627776 := root129_rup_cert (1673024331668 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G029082F01AtanValue.lo = N3.frac (836512165833) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G029082F01AtanValue.hi = N3.frac (418256082917) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1673024331666 : Int) * 549755813888 = (836512165833 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G029082F01AtanPositive.lo) = q11EdgeS002G029082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1673024331668 : Int) * 274877906944 = (418256082917 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G029082F01AtanPositive.hi) = q11EdgeS002G029082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G029082F01 : EV := ⟨⟨((1856007017571 : Rat) / 1099511627776), ((232000877197 : Rat) / 137438953472)⟩, ⟨((186808459429 : Rat) / 137438953472), ((1494467675433 : Rat) / 1099511627776)⟩, ⟨((836512165833 : Rat) / 549755813888), ((418256082917 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G029082F01AtU_exact : edge q11EdgeS002G029082F01U q11EdgeS002G029082Y = q11EdgeS002G029082F01 := by
  refine q11Edge082_exact q11EdgeS002G029082F01U q11EdgeS002G029082Y q11EdgeS002G029082F01LogArgument q11EdgeS002G029082F01AtanArgument q11EdgeS002G029082F01LogValue q11EdgeS002G029082F01AtanValue q11EdgeS002G029082F01
    q11EdgeS002G029082F01LogArgument_exact q11EdgeS002G029082F01AtanArgument_exact q11EdgeS002G029082F01LogValue_exact q11EdgeS002G029082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F01U = N3.frac (76483707803161608661) (19669665174960445000) := rfl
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
  have hInt18 : (0 : Int) * 19669665174960445000 ≤ (76483707803161608661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76483707803161608661 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G029082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3933933034992089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3933933034992088 rfl
  have hInt22 : (0 : Int) * 3933933034992089 ≤ (753047464375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 753047464375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G029082F01LogValue.lo = N3.frac (186808459429) (68719476736) := rfl
  have hBridge25 : q11EdgeS002G029082F01LogValue.hi = N3.frac (1494467675433) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (186808459429 : Int) * (137438953472 : Int) = (186808459429 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F01LogValue.lo) = N3.frac (186808459429) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1494467675433 : Int) * (1099511627776 : Int) = (1494467675433 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F01LogValue.hi) = N3.frac (1494467675433) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G029082F01AtanValue.lo = N3.frac (836512165833) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G029082F01AtanValue.hi = N3.frac (418256082917) (274877906944) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((186808459429 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (49369505957 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F01LogValue.lo) - (1 : Rat)) = N3.frac (49369505957) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2703378196791207339795415040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (76483707803161608661 : Int) * (49369505957 : Int) * (2703378196791207339795415040000 : Int) = (3775962868001634422222942293577 : Int) * 19669665174960445000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS002G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F01LogValue.lo) - (1 : Rat))) = N3.frac (3775962868001634422222942293577) (2703378196791207339795415040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (270337819679120733979541504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (753047464375000 : Int) * (836512165833 : Int) * (270337819679120733979541504 : Int) = (78741670674922519962421875 : Int) * 3933933034992089 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G029082Y * q11EdgeS002G029082F01AtanValue.lo) = N3.frac (78741670674922519962421875) (270337819679120733979541504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2703378196791207339795415040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (270337819679120733979541504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (15626463565267094449684480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3775962868001634422222942293577 : Int) * 270337819679120733979541504 + (78741670674922519962421875 : Int) * 2703378196791207339795415040000) * (15626463565267094449684480000 : Int) = (26377916617056992033798618749 : Int) * 2703378196791207339795415040000 * 270337819679120733979541504 := rfl
  have hBridge57 : ((q11EdgeS002G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082F01AtanValue.lo)) = N3.frac (26377916617056992033798618749) (15626463565267094449684480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1494467675433 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (394956047657 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F01LogValue.hi) - (1 : Rat)) = N3.frac (394956047657) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21627025574329658718363320320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (76483707803161608661 : Int) * (394956047657 : Int) * (21627025574329658718363320320000 : Int) = (30207702944089559085586699957277 : Int) * 19669665174960445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F01LogValue.hi) - (1 : Rat))) = N3.frac (30207702944089559085586699957277) (21627025574329658718363320320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (135168909839560366989770752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (753047464375000 : Int) * (418256082917 : Int) * (135168909839560366989770752 : Int) = (39370835337508325447734375 : Int) * 3933933034992089 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G029082Y * q11EdgeS002G029082F01AtanValue.hi) = N3.frac (39370835337508325447734375) (135168909839560366989770752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21627025574329658718363320320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (135168909839560366989770752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21627025574329658718363320320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((30207702944089559085586699957277 : Int) * 135168909839560366989770752 + (39370835337508325447734375 : Int) * 21627025574329658718363320320000) * (21627025574329658718363320320000 : Int) = (36507036598090891157224199957277 : Int) * 21627025574329658718363320320000 * 135168909839560366989770752 := rfl
  have hBridge77 : ((q11EdgeS002G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082F01AtanValue.hi)) = N3.frac (36507036598090891157224199957277) (21627025574329658718363320320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (15626463565267094449684480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1856007017571 : Int) * 15626463565267094449684480000 ≤ (26377916617056992033798618749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6657084060524862527424692224 rfl
  have hInt80 : (26377916617056992033798618749 : Int) * 1099511627776 < ((1856007017571 : Int)+1) * 15626463565267094449684480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8969379504742231922259787775 rfl
  have hBridge81 : (rdn ((q11EdgeS002G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082F01AtanValue.lo))) = N3.frac (1856007017571) 1099511627776 := root129_rdn_cert (1856007017571 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21627025574329658718363320320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1856007017576 : Int)-1) * 21627025574329658718363320320000 < (36507036598090891157224199957277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15079872540921404407349302525951 rfl
  have hInt84 : (36507036598090891157224199957277 : Int) * 1099511627776 ≤ (1856007017576 : Int) * 21627025574329658718363320320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6547153033408254311014017794048 rfl
  have hBridge85 : (rup ((q11EdgeS002G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082F01AtanValue.hi))) = N3.frac (1856007017576) 1099511627776 := root129_rup_cert (1856007017576 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G029082F01.g.lo = N3.frac (1856007017571) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1856007017571 : Int) * 1099511627776 = (1856007017571 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082F01AtanValue.lo))) = q11EdgeS002G029082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G029082F01.g.hi = N3.frac (232000877197) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1856007017576 : Int) * 137438953472 = (232000877197 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082F01AtanValue.hi))) = q11EdgeS002G029082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G029082F01.l.lo = N3.frac (186808459429) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (186808459429 : Int) * 137438953472 = (186808459429 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F01LogValue.lo) = q11EdgeS002G029082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G029082F01.l.hi = N3.frac (1494467675433) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1494467675433 : Int) * 1099511627776 = (1494467675433 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F01LogValue.hi) = q11EdgeS002G029082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G029082F01.a.lo = N3.frac (836512165833) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (836512165833 : Int) * 549755813888 = (836512165833 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G029082F01AtanValue.lo = q11EdgeS002G029082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G029082F01.a.hi = N3.frac (418256082917) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (418256082917 : Int) * 274877906944 = (418256082917 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G029082F01AtanValue.hi = q11EdgeS002G029082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G029082F01_exact : edge (q11EdgeS002G029082X + frequencyEdge 1) q11EdgeS002G029082Y = q11EdgeS002G029082F01 := by
  rw [q11EdgeS002G029082F01U_exact]
  exact q11EdgeS002G029082F01AtU_exact

end Li2Lean.P0.Q11Data
end
