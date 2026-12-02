/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G033.Coordinates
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
def q11EdgeS000G033082P03U : Rat := ((556527498364467224559 : Rat) / 312706400458633611250)
def q11EdgeS000G033082P03LogArgument : Rat := ((310061101637412232042774267041740532744481 : Rat) / 97785292887795331196318789368216126562500)
def q11EdgeS000G033082P03AtanArgument : Rat := ((556527498364467224559 : Rat) / 18391443706250000000)
theorem q11EdgeS000G033082P03U_exact : q11EdgeS000G033082X - pinnedEdge 3 = q11EdgeS000G033082P03U := by
  have hBridge1 : q11EdgeS000G033082X = N3.frac (3007875994604452926361) (1250825601834534445000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312706400458633611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007875994604452926361 : Int) * 32 - (20 : Int) * 1250825601834534445000) * (312706400458633611250 : Int) = (556527498364467224559 : Int) * 1250825601834534445000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G033082X - pinnedEdge 3) = N3.frac (556527498364467224559) (312706400458633611250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G033082P03U = N3.frac (556527498364467224559) (312706400458633611250) := rfl
  have hInt9 : (312706400458633611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312706400458633611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (556527498364467224559 : Int) * 312706400458633611250 = (556527498364467224559 : Int) * 312706400458633611250 := rfl
  have hBridge12 : (q11EdgeS000G033082X - pinnedEdge 3) = q11EdgeS000G033082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G033082P03LogArgument_exact : q11EdgeS000G033082P03U ^ 2 + q11EdgeS000G033082Y ^ 2 = q11EdgeS000G033082P03LogArgument := by
  have hBridge1 : q11EdgeS000G033082P03U = N3.frac (556527498364467224559) (312706400458633611250) := rfl
  have hInt2 : (312706400458633611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312706400458633611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97785292887795331196318789368216126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556527498364467224559 : Int) * (556527498364467224559 : Int) * (97785292887795331196318789368216126562500 : Int) = (309722856435812069306485204541740532744481 : Int) * 312706400458633611250 * 312706400458633611250 := rfl
  have hBridge6 : (q11EdgeS000G033082P03U * q11EdgeS000G033082P03U) = N3.frac (309722856435812069306485204541740532744481) (97785292887795331196318789368216126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P03U ^ 2) = (q11EdgeS000G033082P03U * q11EdgeS000G033082P03U) := pow_two q11EdgeS000G033082P03U
  have hBridge8 : (q11EdgeS000G033082P03U ^ 2) = N3.frac (309722856435812069306485204541740532744481) (97785292887795331196318789368216126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082Y = N3.frac (14713154965000000) (250165120366906889) := rfl
  have hInt10 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62582587448189011965644025195658321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14713154965000000 : Int) * (14713154965000000 : Int) * (62582587448189011965644025195658321 : Int) = (216476929024104151225000000000000 : Int) * 250165120366906889 * 250165120366906889 := rfl
  have hBridge14 : (q11EdgeS000G033082Y * q11EdgeS000G033082Y) = N3.frac (216476929024104151225000000000000) (62582587448189011965644025195658321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G033082Y ^ 2) = (q11EdgeS000G033082Y * q11EdgeS000G033082Y) := pow_two q11EdgeS000G033082Y
  have hBridge16 : (q11EdgeS000G033082Y ^ 2) = N3.frac (216476929024104151225000000000000) (62582587448189011965644025195658321) := hBridge15.trans hBridge14
  have hInt17 : (97785292887795331196318789368216126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62582587448189011965644025195658321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97785292887795331196318789368216126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((309722856435812069306485204541740532744481 : Int) * 62582587448189011965644025195658321 + (216476929024104151225000000000000 : Int) * 97785292887795331196318789368216126562500) * (97785292887795331196318789368216126562500 : Int) = (310061101637412232042774267041740532744481 : Int) * 97785292887795331196318789368216126562500 * 62582587448189011965644025195658321 := rfl
  have hBridge21 : ((q11EdgeS000G033082P03U ^ 2) + (q11EdgeS000G033082Y ^ 2)) = N3.frac (310061101637412232042774267041740532744481) (97785292887795331196318789368216126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G033082P03LogArgument = N3.frac (310061101637412232042774267041740532744481) (97785292887795331196318789368216126562500) := rfl
  have hInt23 : (97785292887795331196318789368216126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97785292887795331196318789368216126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (310061101637412232042774267041740532744481 : Int) * 97785292887795331196318789368216126562500 = (310061101637412232042774267041740532744481 : Int) * 97785292887795331196318789368216126562500 := rfl
  have hBridge26 : ((q11EdgeS000G033082P03U ^ 2) + (q11EdgeS000G033082Y ^ 2)) = q11EdgeS000G033082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G033082P03AtanArgument_exact : q11EdgeS000G033082P03U / q11EdgeS000G033082Y = q11EdgeS000G033082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G033082P03U = N3.frac (556527498364467224559) (312706400458633611250) := rfl
  have hBridge2 : q11EdgeS000G033082Y = N3.frac (14713154965000000) (250165120366906889) := rfl
  have hInt3 : (312706400458633611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18391443706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14713154965000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (556527498364467224559 : Int) * 250165120366906889 * (18391443706250000000 : Int) = (556527498364467224559 : Int) * 312706400458633611250 * (14713154965000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G033082P03U / q11EdgeS000G033082Y) = N3.frac (556527498364467224559) (18391443706250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G033082P03AtanArgument = N3.frac (556527498364467224559) (18391443706250000000) := rfl
  have hInt10 : (18391443706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (18391443706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (556527498364467224559 : Int) * 18391443706250000000 = (556527498364467224559 : Int) * 18391443706250000000 := rfl
  have hBridge13 : (q11EdgeS000G033082P03U / q11EdgeS000G033082Y) = q11EdgeS000G033082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G033082P03LogK : Int := 2
def q11EdgeS000G033082P03LogDown : Rat := ((435796345881 : Rat) / 549755813888)
def q11EdgeS000G033082P03LogUp : Rat := ((871592691763 : Rat) / 1099511627776)
def q11EdgeS000G033082P03LogY : Rat := ((-113959468007 : Rat) / 985552159769)
theorem q11EdgeS000G033082P03LogK_exact : logRed q11EdgeS000G033082P03LogArgument = q11EdgeS000G033082P03LogK := by
  have hBridge1 : q11EdgeS000G033082P03LogArgument = N3.frac (310061101637412232042774267041740532744481) (97785292887795331196318789368216126562500) := rfl
  have hInt2 : (97785292887795331196318789368216126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (27904491674782571445528729341975190506421 : Int) * 310061101637412232042774267041740532744481 + (-88480559538160960861442810794512417266405 : Int) * 97785292887795331196318789368216126562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G033082P03LogArgument.num = (310061101637412232042774267041740532744481 : Int) ∧ q11EdgeS000G033082P03LogArgument.den = (97785292887795331196318789368216126562500 : Nat) := N3.canonical hInt2 (27904491674782571445528729341975190506421) (-88480559538160960861442810794512417266405) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 310061101637412232042774267041740532744481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (310061101637412232042774267041740532744481 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 310061101637412232042774267041740532744481 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97785292887795331196318789368216126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97785292887795331196318789368216126562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97785292887795331196318789368216126562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (97785292887795331196318789368216126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195570585775590662392637578736432253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (310061101637412232042774267041740532744481 : Int) * 1 * (195570585775590662392637578736432253125000 : Int) = (310061101637412232042774267041740532744481 : Int) * 97785292887795331196318789368216126562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G033082P03LogArgument / pow2z (1 : Int)) = N3.frac (310061101637412232042774267041740532744481) (195570585775590662392637578736432253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (195570585775590662392637578736432253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195570585775590662392637578736432253124999 rfl
  have hInt41 : (4 : Int) * 195570585775590662392637578736432253125000 < (310061101637412232042774267041740532744481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147900961809874046557772486179492585733442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G033082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G033082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G033082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 310061101637412232042774267041740532744481 : Int) - (Nat.log2 97785292887795331196318789368216126562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G033082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G033082P03LogDown_exact : rdn (q11EdgeS000G033082P03LogArgument / pow2z q11EdgeS000G033082P03LogK) = q11EdgeS000G033082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G033082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G033082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G033082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P03LogArgument = N3.frac (310061101637412232042774267041740532744481) (97785292887795331196318789368216126562500) := rfl
  have hInt10 : (97785292887795331196318789368216126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391141171551181324785275157472864506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310061101637412232042774267041740532744481 : Int) * 1 * (391141171551181324785275157472864506250000 : Int) = (310061101637412232042774267041740532744481 : Int) * 97785292887795331196318789368216126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P03LogArgument / pow2z q11EdgeS000G033082P03LogK) = N3.frac (310061101637412232042774267041740532744481) (391141171551181324785275157472864506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391141171551181324785275157472864506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (871592691762 : Int) * 391141171551181324785275157472864506250000 ≤ (310061101637412232042774267041740532744481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134554373141018850387036818975160477804256 rfl
  have hInt18 : (310061101637412232042774267041740532744481 : Int) * 1099511627776 < ((871592691762 : Int)+1) * 391141171551181324785275157472864506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 256586798410162474398238338497704028445743 rfl
  have hBridge19 : (rdn (q11EdgeS000G033082P03LogArgument / pow2z q11EdgeS000G033082P03LogK)) = N3.frac (871592691762) 1099511627776 := root129_rdn_cert (871592691762 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G033082P03LogDown = N3.frac (435796345881) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871592691762 : Int) * 549755813888 = (435796345881 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G033082P03LogArgument / pow2z q11EdgeS000G033082P03LogK)) = q11EdgeS000G033082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G033082P03LogUp_exact : rup (q11EdgeS000G033082P03LogArgument / pow2z q11EdgeS000G033082P03LogK) = q11EdgeS000G033082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G033082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G033082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G033082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P03LogArgument = N3.frac (310061101637412232042774267041740532744481) (97785292887795331196318789368216126562500) := rfl
  have hInt10 : (97785292887795331196318789368216126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391141171551181324785275157472864506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310061101637412232042774267041740532744481 : Int) * 1 * (391141171551181324785275157472864506250000 : Int) = (310061101637412232042774267041740532744481 : Int) * 97785292887795331196318789368216126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P03LogArgument / pow2z q11EdgeS000G033082P03LogK) = N3.frac (310061101637412232042774267041740532744481) (391141171551181324785275157472864506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391141171551181324785275157472864506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((871592691763 : Int)-1) * 391141171551181324785275157472864506250000 < (310061101637412232042774267041740532744481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134554373141018850387036818975160477804255 rfl
  have hInt18 : (310061101637412232042774267041740532744481 : Int) * 1099511627776 ≤ (871592691763 : Int) * 391141171551181324785275157472864506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 256586798410162474398238338497704028445744 rfl
  have hBridge19 : (rup (q11EdgeS000G033082P03LogArgument / pow2z q11EdgeS000G033082P03LogK)) = N3.frac (871592691763) 1099511627776 := root129_rup_cert (871592691763 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G033082P03LogUp = N3.frac (871592691763) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871592691763 : Int) * 1099511627776 = (871592691763 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G033082P03LogArgument / pow2z q11EdgeS000G033082P03LogK)) = q11EdgeS000G033082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G033082P03LogY_exact : logCoordinate q11EdgeS000G033082P03LogDown = q11EdgeS000G033082P03LogY := by
  have hBridge1 : q11EdgeS000G033082P03LogDown = N3.frac (435796345881) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((435796345881 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-113959468007 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G033082P03LogDown - (1 : Rat)) = N3.frac (-113959468007) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((435796345881 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (985552159769 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G033082P03LogDown + (1 : Rat)) = N3.frac (985552159769) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-113959468007 : Int) * 549755813888 * (985552159769 : Int) = (-113959468007 : Int) * 549755813888 * (985552159769 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G033082P03LogDown - (1 : Rat)) / (q11EdgeS000G033082P03LogDown + (1 : Rat))) = N3.frac (-113959468007) (985552159769) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G033082P03LogDown = ((q11EdgeS000G033082P03LogDown - (1 : Rat)) / (q11EdgeS000G033082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G033082P03LogDown = N3.frac (-113959468007) (985552159769) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G033082P03LogY = N3.frac (-113959468007) (985552159769) := rfl
  have hInt23 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-113959468007 : Int) * 985552159769 = (-113959468007 : Int) * 985552159769 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G033082P03LogDown = q11EdgeS000G033082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G033082P03LogH0 : Rat := ((39080086107732556568765840895878812391583290892723107156345737271029161642838682666437338821326958453497110074045578056284 : Rat) / 38905289724194696238707505037642385803008268623158454562834567849277924198758035350818490353409137848094245782106983526045)
def q11EdgeS000G033082P03LogH1 : Rat := ((13459583363981768884532613173591337776801295301800619354352380733396698442173155077903576382507311 : Rat) / 40054325779580715019596245763518006921191996408392005537126653890571028106409251807042755441476845)
def q11EdgeS000G033082P03LogH2 : Rat := ((8327052671597727029790578461919680611917250690914263142468999103565601504 : Rat) / 41237297679319436167683345515742961026718189748597439913266225854615619645)
def q11EdgeS000G033082P03LogH3 : Rat := ((8580306946279657562853583764030397919256195253645 : Rat) / 59437290767320637229148810103853130623710436848223)
def q11EdgeS000G033082P03LogH4 : Rat := ((981938590819517421130492 : Rat) / 8741817536628064519200249)
def q11EdgeS000G033082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G033082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G033082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G033082P03LogP1 : Rat := ((12986760348438456552049 : Rat) / 971313059625340502133361)
def q11EdgeS000G033082P03LogP2 : Rat := ((168655944347773341433133746854138697446098401 : Rat) / 943449059798740273478552541331002073392229156321)
def q11EdgeS000G033082P03LogP3 : Rat := ((2190294330584105856456579566461329630616089635220843854930032173649 : Rat) / 916384392873765248170741011460954689482626438857720886961471685658124881)
def q11EdgeS000G033082P03LogP4 : Rat := ((28444827563839218515825266919450606323633181515431808647386863494397915126850777374756801 : Rat) / 890096128435127000435472128078177931582044364630933456380592308679356180142427817934283454255041)
def q11EdgeS000G033082P03LogP5 : Rat := ((369406158724236422685896287109488669823574869663719043229711624150048750904825403217200291677597914896373235249 : Rat) / 864561993870993249749055667503164128955739302736854545840768174428398315527956341129299785631314174402094350713488522801)
def q11EdgeS000G033082P03LogP6 : Rat := ((4797389254588876391374459882775091241607303639680330595316075595791292856315121843901237394783622792803695152240244650514283689975201 : Rat) / 839760355502619336154812936865100618197227173611325483714913207163230785676455323918899930462599377393080701250036290382205233984117328991264161)
theorem q11EdgeS000G033082P03LogH6_exact : hsum (q11EdgeS000G033082P03LogY ^ 2) 6 0 = q11EdgeS000G033082P03LogH6 := by
  have hBridge1 : q11EdgeS000G033082P03LogY = N3.frac (-113959468007) (985552159769) := rfl
  have hInt2 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113959468007 : Int) * (-113959468007 : Int) * (971313059625340502133361 : Int) = (12986760348438456552049 : Int) * 985552159769 * 985552159769 := rfl
  have hBridge6 : (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogY) = N3.frac (12986760348438456552049) (971313059625340502133361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P03LogY ^ 2) = (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogY) := pow_two q11EdgeS000G033082P03LogY
  have hBridge8 : (q11EdgeS000G033082P03LogY ^ 2) = N3.frac (12986760348438456552049) (971313059625340502133361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G033082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G033082P03LogH5_exact : hsum (q11EdgeS000G033082P03LogY ^ 2) 5 1 = q11EdgeS000G033082P03LogH5 := by
  have hBridge1 : q11EdgeS000G033082P03LogY = N3.frac (-113959468007) (985552159769) := rfl
  have hInt2 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113959468007 : Int) * (-113959468007 : Int) * (971313059625340502133361 : Int) = (12986760348438456552049 : Int) * 985552159769 * 985552159769 := rfl
  have hBridge6 : (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogY) = N3.frac (12986760348438456552049) (971313059625340502133361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P03LogY ^ 2) = (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogY) := pow_two q11EdgeS000G033082P03LogY
  have hBridge8 : (q11EdgeS000G033082P03LogY ^ 2) = N3.frac (12986760348438456552049) (971313059625340502133361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12986760348438456552049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 971313059625340502133361 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G033082P03LogY ^ 2) * q11EdgeS000G033082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G033082P03LogY ^ 2) * q11EdgeS000G033082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G033082P03LogY ^ 2) * q11EdgeS000G033082P03LogH6)) = q11EdgeS000G033082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P03LogY ^ 2) 5 0 q11EdgeS000G033082P03LogH6 q11EdgeS000G033082P03LogH5 q11EdgeS000G033082P03LogH6_exact hBridge32
theorem q11EdgeS000G033082P03LogH4_exact : hsum (q11EdgeS000G033082P03LogY ^ 2) 4 2 = q11EdgeS000G033082P03LogH4 := by
  have hBridge1 : q11EdgeS000G033082P03LogY = N3.frac (-113959468007) (985552159769) := rfl
  have hInt2 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113959468007 : Int) * (-113959468007 : Int) * (971313059625340502133361 : Int) = (12986760348438456552049 : Int) * 985552159769 * 985552159769 := rfl
  have hBridge6 : (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogY) = N3.frac (12986760348438456552049) (971313059625340502133361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P03LogY ^ 2) = (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogY) := pow_two q11EdgeS000G033082P03LogY
  have hBridge8 : (q11EdgeS000G033082P03LogY ^ 2) = N3.frac (12986760348438456552049) (971313059625340502133361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P03LogH4 = N3.frac (981938590819517421130492) (8741817536628064519200249) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12986760348438456552049 : Int) * (1 : Int) * (971313059625340502133361 : Int) = (1180614577130768777459 : Int) * 971313059625340502133361 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G033082P03LogY ^ 2) * q11EdgeS000G033082P03LogH5) = N3.frac (1180614577130768777459) (971313059625340502133361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8741817536628064519200249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 971313059625340502133361 + (1180614577130768777459 : Int) * 9) * (8741817536628064519200249 : Int) = (981938590819517421130492 : Int) * 9 * 971313059625340502133361 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G033082P03LogY ^ 2) * q11EdgeS000G033082P03LogH5)) = N3.frac (981938590819517421130492) (8741817536628064519200249) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8741817536628064519200249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8741817536628064519200249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (981938590819517421130492 : Int) * 8741817536628064519200249 = (981938590819517421130492 : Int) * 8741817536628064519200249 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G033082P03LogY ^ 2) * q11EdgeS000G033082P03LogH5)) = q11EdgeS000G033082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P03LogY ^ 2) 4 1 q11EdgeS000G033082P03LogH5 q11EdgeS000G033082P03LogH4 q11EdgeS000G033082P03LogH5_exact hBridge32
theorem q11EdgeS000G033082P03LogH3_exact : hsum (q11EdgeS000G033082P03LogY ^ 2) 3 3 = q11EdgeS000G033082P03LogH3 := by
  have hBridge1 : q11EdgeS000G033082P03LogY = N3.frac (-113959468007) (985552159769) := rfl
  have hInt2 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113959468007 : Int) * (-113959468007 : Int) * (971313059625340502133361 : Int) = (12986760348438456552049 : Int) * 985552159769 * 985552159769 := rfl
  have hBridge6 : (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogY) = N3.frac (12986760348438456552049) (971313059625340502133361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P03LogY ^ 2) = (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogY) := pow_two q11EdgeS000G033082P03LogY
  have hBridge8 : (q11EdgeS000G033082P03LogY ^ 2) = N3.frac (12986760348438456552049) (971313059625340502133361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P03LogH3 = N3.frac (8580306946279657562853583764030397919256195253645) (59437290767320637229148810103853130623710436848223) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P03LogH4 = N3.frac (981938590819517421130492) (8741817536628064519200249) := rfl
  have hInt19 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8741817536628064519200249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8491041538188662461306972871979018660530062406889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12986760348438456552049 : Int) * (981938590819517421130492 : Int) * (8491041538188662461306972871979018660530062406889 : Int) = (12752201155856443078087270293054179818018978108 : Int) * 971313059625340502133361 * 8741817536628064519200249 := rfl
  have hBridge23 : ((q11EdgeS000G033082P03LogY ^ 2) * q11EdgeS000G033082P03LogH4) = N3.frac (12752201155856443078087270293054179818018978108) (8491041538188662461306972871979018660530062406889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8491041538188662461306972871979018660530062406889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59437290767320637229148810103853130623710436848223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8491041538188662461306972871979018660530062406889 + (12752201155856443078087270293054179818018978108 : Int) * 7) * (59437290767320637229148810103853130623710436848223 : Int) = (8580306946279657562853583764030397919256195253645 : Int) * 7 * 8491041538188662461306972871979018660530062406889 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G033082P03LogY ^ 2) * q11EdgeS000G033082P03LogH4)) = N3.frac (8580306946279657562853583764030397919256195253645) (59437290767320637229148810103853130623710436848223) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59437290767320637229148810103853130623710436848223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59437290767320637229148810103853130623710436848223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8580306946279657562853583764030397919256195253645 : Int) * 59437290767320637229148810103853130623710436848223 = (8580306946279657562853583764030397919256195253645 : Int) * 59437290767320637229148810103853130623710436848223 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G033082P03LogY ^ 2) * q11EdgeS000G033082P03LogH4)) = q11EdgeS000G033082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P03LogY ^ 2) 3 2 q11EdgeS000G033082P03LogH4 q11EdgeS000G033082P03LogH3 q11EdgeS000G033082P03LogH4_exact hBridge32
theorem q11EdgeS000G033082P03LogH2_exact : hsum (q11EdgeS000G033082P03LogY ^ 2) 2 4 = q11EdgeS000G033082P03LogH2 := by
  have hBridge1 : q11EdgeS000G033082P03LogY = N3.frac (-113959468007) (985552159769) := rfl
  have hInt2 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113959468007 : Int) * (-113959468007 : Int) * (971313059625340502133361 : Int) = (12986760348438456552049 : Int) * 985552159769 * 985552159769 := rfl
  have hBridge6 : (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogY) = N3.frac (12986760348438456552049) (971313059625340502133361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P03LogY ^ 2) = (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogY) := pow_two q11EdgeS000G033082P03LogY
  have hBridge8 : (q11EdgeS000G033082P03LogY ^ 2) = N3.frac (12986760348438456552049) (971313059625340502133361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P03LogH2 = N3.frac (8327052671597727029790578461919680611917250690914263142468999103565601504) (41237297679319436167683345515742961026718189748597439913266225854615619645) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P03LogH3 = N3.frac (8580306946279657562853583764030397919256195253645) (59437290767320637229148810103853130623710436848223) := rfl
  have hInt19 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59437290767320637229148810103853130623710436848223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8247459535863887233536669103148592205343637949719487982653245170923123929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12986760348438456552049 : Int) * (8580306946279657562853583764030397919256195253645 : Int) * (8247459535863887233536669103148592205343637949719487982653245170923123929 : Int) = (15918627146767959250781871754217681314722548238955031963150786528495515 : Int) * 971313059625340502133361 * 59437290767320637229148810103853130623710436848223 := rfl
  have hBridge23 : ((q11EdgeS000G033082P03LogY ^ 2) * q11EdgeS000G033082P03LogH3) = N3.frac (15918627146767959250781871754217681314722548238955031963150786528495515) (8247459535863887233536669103148592205343637949719487982653245170923123929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8247459535863887233536669103148592205343637949719487982653245170923123929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41237297679319436167683345515742961026718189748597439913266225854615619645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8247459535863887233536669103148592205343637949719487982653245170923123929 + (15918627146767959250781871754217681314722548238955031963150786528495515 : Int) * 5) * (41237297679319436167683345515742961026718189748597439913266225854615619645 : Int) = (8327052671597727029790578461919680611917250690914263142468999103565601504 : Int) * 5 * 8247459535863887233536669103148592205343637949719487982653245170923123929 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G033082P03LogY ^ 2) * q11EdgeS000G033082P03LogH3)) = N3.frac (8327052671597727029790578461919680611917250690914263142468999103565601504) (41237297679319436167683345515742961026718189748597439913266225854615619645) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41237297679319436167683345515742961026718189748597439913266225854615619645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41237297679319436167683345515742961026718189748597439913266225854615619645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8327052671597727029790578461919680611917250690914263142468999103565601504 : Int) * 41237297679319436167683345515742961026718189748597439913266225854615619645 = (8327052671597727029790578461919680611917250690914263142468999103565601504 : Int) * 41237297679319436167683345515742961026718189748597439913266225854615619645 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G033082P03LogY ^ 2) * q11EdgeS000G033082P03LogH3)) = q11EdgeS000G033082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P03LogY ^ 2) 2 3 q11EdgeS000G033082P03LogH3 q11EdgeS000G033082P03LogH2 q11EdgeS000G033082P03LogH3_exact hBridge32
theorem q11EdgeS000G033082P03LogH1_exact : hsum (q11EdgeS000G033082P03LogY ^ 2) 1 5 = q11EdgeS000G033082P03LogH1 := by
  have hBridge1 : q11EdgeS000G033082P03LogY = N3.frac (-113959468007) (985552159769) := rfl
  have hInt2 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113959468007 : Int) * (-113959468007 : Int) * (971313059625340502133361 : Int) = (12986760348438456552049 : Int) * 985552159769 * 985552159769 := rfl
  have hBridge6 : (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogY) = N3.frac (12986760348438456552049) (971313059625340502133361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P03LogY ^ 2) = (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogY) := pow_two q11EdgeS000G033082P03LogY
  have hBridge8 : (q11EdgeS000G033082P03LogY ^ 2) = N3.frac (12986760348438456552049) (971313059625340502133361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P03LogH1 = N3.frac (13459583363981768884532613173591337776801295301800619354352380733396698442173155077903576382507311) (40054325779580715019596245763518006921191996408392005537126653890571028106409251807042755441476845) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P03LogH2 = N3.frac (8327052671597727029790578461919680611917250690914263142468999103565601504) (41237297679319436167683345515742961026718189748597439913266225854615619645) := rfl
  have hInt19 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41237297679319436167683345515742961026718189748597439913266225854615619645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40054325779580715019596245763518006921191996408392005537126653890571028106409251807042755441476845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12986760348438456552049 : Int) * (8327052671597727029790578461919680611917250690914263142468999103565601504 : Int) * (40054325779580715019596245763518006921191996408392005537126653890571028106409251807042755441476845 : Int) = (108141437454863878000531252418668803070629832336617508643496103206355740036737808889324568681696 : Int) * 971313059625340502133361 * 41237297679319436167683345515742961026718189748597439913266225854615619645 := rfl
  have hBridge23 : ((q11EdgeS000G033082P03LogY ^ 2) * q11EdgeS000G033082P03LogH2) = N3.frac (108141437454863878000531252418668803070629832336617508643496103206355740036737808889324568681696) (40054325779580715019596245763518006921191996408392005537126653890571028106409251807042755441476845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40054325779580715019596245763518006921191996408392005537126653890571028106409251807042755441476845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40054325779580715019596245763518006921191996408392005537126653890571028106409251807042755441476845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40054325779580715019596245763518006921191996408392005537126653890571028106409251807042755441476845 + (108141437454863878000531252418668803070629832336617508643496103206355740036737808889324568681696 : Int) * 3) * (40054325779580715019596245763518006921191996408392005537126653890571028106409251807042755441476845 : Int) = (13459583363981768884532613173591337776801295301800619354352380733396698442173155077903576382507311 : Int) * 3 * 40054325779580715019596245763518006921191996408392005537126653890571028106409251807042755441476845 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G033082P03LogY ^ 2) * q11EdgeS000G033082P03LogH2)) = N3.frac (13459583363981768884532613173591337776801295301800619354352380733396698442173155077903576382507311) (40054325779580715019596245763518006921191996408392005537126653890571028106409251807042755441476845) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40054325779580715019596245763518006921191996408392005537126653890571028106409251807042755441476845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40054325779580715019596245763518006921191996408392005537126653890571028106409251807042755441476845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13459583363981768884532613173591337776801295301800619354352380733396698442173155077903576382507311 : Int) * 40054325779580715019596245763518006921191996408392005537126653890571028106409251807042755441476845 = (13459583363981768884532613173591337776801295301800619354352380733396698442173155077903576382507311 : Int) * 40054325779580715019596245763518006921191996408392005537126653890571028106409251807042755441476845 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G033082P03LogY ^ 2) * q11EdgeS000G033082P03LogH2)) = q11EdgeS000G033082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P03LogY ^ 2) 1 4 q11EdgeS000G033082P03LogH2 q11EdgeS000G033082P03LogH1 q11EdgeS000G033082P03LogH2_exact hBridge32
theorem q11EdgeS000G033082P03LogH0_exact : hsum (q11EdgeS000G033082P03LogY ^ 2) 0 6 = q11EdgeS000G033082P03LogH0 := by
  have hBridge1 : q11EdgeS000G033082P03LogY = N3.frac (-113959468007) (985552159769) := rfl
  have hInt2 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113959468007 : Int) * (-113959468007 : Int) * (971313059625340502133361 : Int) = (12986760348438456552049 : Int) * 985552159769 * 985552159769 := rfl
  have hBridge6 : (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogY) = N3.frac (12986760348438456552049) (971313059625340502133361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P03LogY ^ 2) = (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogY) := pow_two q11EdgeS000G033082P03LogY
  have hBridge8 : (q11EdgeS000G033082P03LogY ^ 2) = N3.frac (12986760348438456552049) (971313059625340502133361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P03LogH0 = N3.frac (39080086107732556568765840895878812391583290892723107156345737271029161642838682666437338821326958453497110074045578056284) (38905289724194696238707505037642385803008268623158454562834567849277924198758035350818490353409137848094245782106983526045) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P03LogH1 = N3.frac (13459583363981768884532613173591337776801295301800619354352380733396698442173155077903576382507311) (40054325779580715019596245763518006921191996408392005537126653890571028106409251807042755441476845) := rfl
  have hInt19 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40054325779580715019596245763518006921191996408392005537126653890571028106409251807042755441476845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38905289724194696238707505037642385803008268623158454562834567849277924198758035350818490353409137848094245782106983526045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12986760348438456552049 : Int) * (13459583363981768884532613173591337776801295301800619354352380733396698442173155077903576382507311 : Int) * (38905289724194696238707505037642385803008268623158454562834567849277924198758035350818490353409137848094245782106983526045 : Int) = (174796383537860330058335858236426588575022269564652593511169421751237444080647315618848467917820605402864291938594530239 : Int) * 971313059625340502133361 * 40054325779580715019596245763518006921191996408392005537126653890571028106409251807042755441476845 := rfl
  have hBridge23 : ((q11EdgeS000G033082P03LogY ^ 2) * q11EdgeS000G033082P03LogH1) = N3.frac (174796383537860330058335858236426588575022269564652593511169421751237444080647315618848467917820605402864291938594530239) (38905289724194696238707505037642385803008268623158454562834567849277924198758035350818490353409137848094245782106983526045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38905289724194696238707505037642385803008268623158454562834567849277924198758035350818490353409137848094245782106983526045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38905289724194696238707505037642385803008268623158454562834567849277924198758035350818490353409137848094245782106983526045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38905289724194696238707505037642385803008268623158454562834567849277924198758035350818490353409137848094245782106983526045 + (174796383537860330058335858236426588575022269564652593511169421751237444080647315618848467917820605402864291938594530239 : Int) * 1) * (38905289724194696238707505037642385803008268623158454562834567849277924198758035350818490353409137848094245782106983526045 : Int) = (39080086107732556568765840895878812391583290892723107156345737271029161642838682666437338821326958453497110074045578056284 : Int) * 1 * 38905289724194696238707505037642385803008268623158454562834567849277924198758035350818490353409137848094245782106983526045 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G033082P03LogY ^ 2) * q11EdgeS000G033082P03LogH1)) = N3.frac (39080086107732556568765840895878812391583290892723107156345737271029161642838682666437338821326958453497110074045578056284) (38905289724194696238707505037642385803008268623158454562834567849277924198758035350818490353409137848094245782106983526045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38905289724194696238707505037642385803008268623158454562834567849277924198758035350818490353409137848094245782106983526045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38905289724194696238707505037642385803008268623158454562834567849277924198758035350818490353409137848094245782106983526045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39080086107732556568765840895878812391583290892723107156345737271029161642838682666437338821326958453497110074045578056284 : Int) * 38905289724194696238707505037642385803008268623158454562834567849277924198758035350818490353409137848094245782106983526045 = (39080086107732556568765840895878812391583290892723107156345737271029161642838682666437338821326958453497110074045578056284 : Int) * 38905289724194696238707505037642385803008268623158454562834567849277924198758035350818490353409137848094245782106983526045 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G033082P03LogY ^ 2) * q11EdgeS000G033082P03LogH1)) = q11EdgeS000G033082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P03LogY ^ 2) 0 5 q11EdgeS000G033082P03LogH1 q11EdgeS000G033082P03LogH0 q11EdgeS000G033082P03LogH1_exact hBridge32
theorem q11EdgeS000G033082P03LogP0_exact : (q11EdgeS000G033082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G033082P03LogP0 := by
  have hBridge1 : q11EdgeS000G033082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G033082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G033082P03LogP1_exact : (q11EdgeS000G033082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G033082P03LogP1 := by
  have hBridge1 : q11EdgeS000G033082P03LogP1 = N3.frac (12986760348438456552049) (971313059625340502133361) := rfl
  have hBridge2 : q11EdgeS000G033082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G033082P03LogY = N3.frac (-113959468007) (985552159769) := rfl
  have hInt4 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113959468007 : Int) * (-113959468007 : Int) * (971313059625340502133361 : Int) = (12986760348438456552049 : Int) * 985552159769 * 985552159769 := rfl
  have hBridge8 : (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogY) = N3.frac (12986760348438456552049) (971313059625340502133361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P03LogY ^ 2) = (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogY) := pow_two q11EdgeS000G033082P03LogY
  have hBridge10 : (q11EdgeS000G033082P03LogY ^ 2) = N3.frac (12986760348438456552049) (971313059625340502133361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (12986760348438456552049 : Int) * (971313059625340502133361 : Int) = (12986760348438456552049 : Int) * 1 * 971313059625340502133361 := rfl
  have hBridge15 : (q11EdgeS000G033082P03LogP0 * (q11EdgeS000G033082P03LogY ^ 2)) = N3.frac (12986760348438456552049) (971313059625340502133361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12986760348438456552049 : Int) * 971313059625340502133361 = (12986760348438456552049 : Int) * 971313059625340502133361 := rfl
  have hBridge19 : (q11EdgeS000G033082P03LogP0 * (q11EdgeS000G033082P03LogY ^ 2)) = q11EdgeS000G033082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P03LogY ^ 2) 0 q11EdgeS000G033082P03LogP0 q11EdgeS000G033082P03LogP1 q11EdgeS000G033082P03LogP0_exact hBridge19
theorem q11EdgeS000G033082P03LogP2_exact : (q11EdgeS000G033082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G033082P03LogP2 := by
  have hBridge1 : q11EdgeS000G033082P03LogP2 = N3.frac (168655944347773341433133746854138697446098401) (943449059798740273478552541331002073392229156321) := rfl
  have hBridge2 : q11EdgeS000G033082P03LogP1 = N3.frac (12986760348438456552049) (971313059625340502133361) := rfl
  have hBridge3 : q11EdgeS000G033082P03LogY = N3.frac (-113959468007) (985552159769) := rfl
  have hInt4 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113959468007 : Int) * (-113959468007 : Int) * (971313059625340502133361 : Int) = (12986760348438456552049 : Int) * 985552159769 * 985552159769 := rfl
  have hBridge8 : (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogY) = N3.frac (12986760348438456552049) (971313059625340502133361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P03LogY ^ 2) = (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogY) := pow_two q11EdgeS000G033082P03LogY
  have hBridge10 : (q11EdgeS000G033082P03LogY ^ 2) = N3.frac (12986760348438456552049) (971313059625340502133361) := hBridge9.trans hBridge8
  have hInt11 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (943449059798740273478552541331002073392229156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12986760348438456552049 : Int) * (12986760348438456552049 : Int) * (943449059798740273478552541331002073392229156321 : Int) = (168655944347773341433133746854138697446098401 : Int) * 971313059625340502133361 * 971313059625340502133361 := rfl
  have hBridge15 : (q11EdgeS000G033082P03LogP1 * (q11EdgeS000G033082P03LogY ^ 2)) = N3.frac (168655944347773341433133746854138697446098401) (943449059798740273478552541331002073392229156321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (943449059798740273478552541331002073392229156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (943449059798740273478552541331002073392229156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (168655944347773341433133746854138697446098401 : Int) * 943449059798740273478552541331002073392229156321 = (168655944347773341433133746854138697446098401 : Int) * 943449059798740273478552541331002073392229156321 := rfl
  have hBridge19 : (q11EdgeS000G033082P03LogP1 * (q11EdgeS000G033082P03LogY ^ 2)) = q11EdgeS000G033082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P03LogY ^ 2) 1 q11EdgeS000G033082P03LogP1 q11EdgeS000G033082P03LogP2 q11EdgeS000G033082P03LogP1_exact hBridge19
theorem q11EdgeS000G033082P03LogP3_exact : (q11EdgeS000G033082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G033082P03LogP3 := by
  have hBridge1 : q11EdgeS000G033082P03LogP3 = N3.frac (2190294330584105856456579566461329630616089635220843854930032173649) (916384392873765248170741011460954689482626438857720886961471685658124881) := rfl
  have hBridge2 : q11EdgeS000G033082P03LogP2 = N3.frac (168655944347773341433133746854138697446098401) (943449059798740273478552541331002073392229156321) := rfl
  have hBridge3 : q11EdgeS000G033082P03LogY = N3.frac (-113959468007) (985552159769) := rfl
  have hInt4 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113959468007 : Int) * (-113959468007 : Int) * (971313059625340502133361 : Int) = (12986760348438456552049 : Int) * 985552159769 * 985552159769 := rfl
  have hBridge8 : (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogY) = N3.frac (12986760348438456552049) (971313059625340502133361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P03LogY ^ 2) = (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogY) := pow_two q11EdgeS000G033082P03LogY
  have hBridge10 : (q11EdgeS000G033082P03LogY ^ 2) = N3.frac (12986760348438456552049) (971313059625340502133361) := hBridge9.trans hBridge8
  have hInt11 : (943449059798740273478552541331002073392229156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (916384392873765248170741011460954689482626438857720886961471685658124881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (168655944347773341433133746854138697446098401 : Int) * (12986760348438456552049 : Int) * (916384392873765248170741011460954689482626438857720886961471685658124881 : Int) = (2190294330584105856456579566461329630616089635220843854930032173649 : Int) * 943449059798740273478552541331002073392229156321 * 971313059625340502133361 := rfl
  have hBridge15 : (q11EdgeS000G033082P03LogP2 * (q11EdgeS000G033082P03LogY ^ 2)) = N3.frac (2190294330584105856456579566461329630616089635220843854930032173649) (916384392873765248170741011460954689482626438857720886961471685658124881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (916384392873765248170741011460954689482626438857720886961471685658124881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (916384392873765248170741011460954689482626438857720886961471685658124881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2190294330584105856456579566461329630616089635220843854930032173649 : Int) * 916384392873765248170741011460954689482626438857720886961471685658124881 = (2190294330584105856456579566461329630616089635220843854930032173649 : Int) * 916384392873765248170741011460954689482626438857720886961471685658124881 := rfl
  have hBridge19 : (q11EdgeS000G033082P03LogP2 * (q11EdgeS000G033082P03LogY ^ 2)) = q11EdgeS000G033082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P03LogY ^ 2) 2 q11EdgeS000G033082P03LogP2 q11EdgeS000G033082P03LogP3 q11EdgeS000G033082P03LogP2_exact hBridge19
theorem q11EdgeS000G033082P03LogP4_exact : (q11EdgeS000G033082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G033082P03LogP4 := by
  have hBridge1 : q11EdgeS000G033082P03LogP4 = N3.frac (28444827563839218515825266919450606323633181515431808647386863494397915126850777374756801) (890096128435127000435472128078177931582044364630933456380592308679356180142427817934283454255041) := rfl
  have hBridge2 : q11EdgeS000G033082P03LogP3 = N3.frac (2190294330584105856456579566461329630616089635220843854930032173649) (916384392873765248170741011460954689482626438857720886961471685658124881) := rfl
  have hBridge3 : q11EdgeS000G033082P03LogY = N3.frac (-113959468007) (985552159769) := rfl
  have hInt4 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113959468007 : Int) * (-113959468007 : Int) * (971313059625340502133361 : Int) = (12986760348438456552049 : Int) * 985552159769 * 985552159769 := rfl
  have hBridge8 : (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogY) = N3.frac (12986760348438456552049) (971313059625340502133361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P03LogY ^ 2) = (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogY) := pow_two q11EdgeS000G033082P03LogY
  have hBridge10 : (q11EdgeS000G033082P03LogY ^ 2) = N3.frac (12986760348438456552049) (971313059625340502133361) := hBridge9.trans hBridge8
  have hInt11 : (916384392873765248170741011460954689482626438857720886961471685658124881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (890096128435127000435472128078177931582044364630933456380592308679356180142427817934283454255041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2190294330584105856456579566461329630616089635220843854930032173649 : Int) * (12986760348438456552049 : Int) * (890096128435127000435472128078177931582044364630933456380592308679356180142427817934283454255041 : Int) = (28444827563839218515825266919450606323633181515431808647386863494397915126850777374756801 : Int) * 916384392873765248170741011460954689482626438857720886961471685658124881 * 971313059625340502133361 := rfl
  have hBridge15 : (q11EdgeS000G033082P03LogP3 * (q11EdgeS000G033082P03LogY ^ 2)) = N3.frac (28444827563839218515825266919450606323633181515431808647386863494397915126850777374756801) (890096128435127000435472128078177931582044364630933456380592308679356180142427817934283454255041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (890096128435127000435472128078177931582044364630933456380592308679356180142427817934283454255041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (890096128435127000435472128078177931582044364630933456380592308679356180142427817934283454255041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28444827563839218515825266919450606323633181515431808647386863494397915126850777374756801 : Int) * 890096128435127000435472128078177931582044364630933456380592308679356180142427817934283454255041 = (28444827563839218515825266919450606323633181515431808647386863494397915126850777374756801 : Int) * 890096128435127000435472128078177931582044364630933456380592308679356180142427817934283454255041 := rfl
  have hBridge19 : (q11EdgeS000G033082P03LogP3 * (q11EdgeS000G033082P03LogY ^ 2)) = q11EdgeS000G033082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P03LogY ^ 2) 3 q11EdgeS000G033082P03LogP3 q11EdgeS000G033082P03LogP4 q11EdgeS000G033082P03LogP3_exact hBridge19
theorem q11EdgeS000G033082P03LogP5_exact : (q11EdgeS000G033082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G033082P03LogP5 := by
  have hBridge1 : q11EdgeS000G033082P03LogP5 = N3.frac (369406158724236422685896287109488669823574869663719043229711624150048750904825403217200291677597914896373235249) (864561993870993249749055667503164128955739302736854545840768174428398315527956341129299785631314174402094350713488522801) := rfl
  have hBridge2 : q11EdgeS000G033082P03LogP4 = N3.frac (28444827563839218515825266919450606323633181515431808647386863494397915126850777374756801) (890096128435127000435472128078177931582044364630933456380592308679356180142427817934283454255041) := rfl
  have hBridge3 : q11EdgeS000G033082P03LogY = N3.frac (-113959468007) (985552159769) := rfl
  have hInt4 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113959468007 : Int) * (-113959468007 : Int) * (971313059625340502133361 : Int) = (12986760348438456552049 : Int) * 985552159769 * 985552159769 := rfl
  have hBridge8 : (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogY) = N3.frac (12986760348438456552049) (971313059625340502133361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P03LogY ^ 2) = (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogY) := pow_two q11EdgeS000G033082P03LogY
  have hBridge10 : (q11EdgeS000G033082P03LogY ^ 2) = N3.frac (12986760348438456552049) (971313059625340502133361) := hBridge9.trans hBridge8
  have hInt11 : (890096128435127000435472128078177931582044364630933456380592308679356180142427817934283454255041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (864561993870993249749055667503164128955739302736854545840768174428398315527956341129299785631314174402094350713488522801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28444827563839218515825266919450606323633181515431808647386863494397915126850777374756801 : Int) * (12986760348438456552049 : Int) * (864561993870993249749055667503164128955739302736854545840768174428398315527956341129299785631314174402094350713488522801 : Int) = (369406158724236422685896287109488669823574869663719043229711624150048750904825403217200291677597914896373235249 : Int) * 890096128435127000435472128078177931582044364630933456380592308679356180142427817934283454255041 * 971313059625340502133361 := rfl
  have hBridge15 : (q11EdgeS000G033082P03LogP4 * (q11EdgeS000G033082P03LogY ^ 2)) = N3.frac (369406158724236422685896287109488669823574869663719043229711624150048750904825403217200291677597914896373235249) (864561993870993249749055667503164128955739302736854545840768174428398315527956341129299785631314174402094350713488522801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (864561993870993249749055667503164128955739302736854545840768174428398315527956341129299785631314174402094350713488522801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (864561993870993249749055667503164128955739302736854545840768174428398315527956341129299785631314174402094350713488522801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (369406158724236422685896287109488669823574869663719043229711624150048750904825403217200291677597914896373235249 : Int) * 864561993870993249749055667503164128955739302736854545840768174428398315527956341129299785631314174402094350713488522801 = (369406158724236422685896287109488669823574869663719043229711624150048750904825403217200291677597914896373235249 : Int) * 864561993870993249749055667503164128955739302736854545840768174428398315527956341129299785631314174402094350713488522801 := rfl
  have hBridge19 : (q11EdgeS000G033082P03LogP4 * (q11EdgeS000G033082P03LogY ^ 2)) = q11EdgeS000G033082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P03LogY ^ 2) 4 q11EdgeS000G033082P03LogP4 q11EdgeS000G033082P03LogP5 q11EdgeS000G033082P03LogP4_exact hBridge19
theorem q11EdgeS000G033082P03LogP6_exact : (q11EdgeS000G033082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G033082P03LogP6 := by
  have hBridge1 : q11EdgeS000G033082P03LogP6 = N3.frac (4797389254588876391374459882775091241607303639680330595316075595791292856315121843901237394783622792803695152240244650514283689975201) (839760355502619336154812936865100618197227173611325483714913207163230785676455323918899930462599377393080701250036290382205233984117328991264161) := rfl
  have hBridge2 : q11EdgeS000G033082P03LogP5 = N3.frac (369406158724236422685896287109488669823574869663719043229711624150048750904825403217200291677597914896373235249) (864561993870993249749055667503164128955739302736854545840768174428398315527956341129299785631314174402094350713488522801) := rfl
  have hBridge3 : q11EdgeS000G033082P03LogY = N3.frac (-113959468007) (985552159769) := rfl
  have hInt4 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113959468007 : Int) * (-113959468007 : Int) * (971313059625340502133361 : Int) = (12986760348438456552049 : Int) * 985552159769 * 985552159769 := rfl
  have hBridge8 : (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogY) = N3.frac (12986760348438456552049) (971313059625340502133361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P03LogY ^ 2) = (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogY) := pow_two q11EdgeS000G033082P03LogY
  have hBridge10 : (q11EdgeS000G033082P03LogY ^ 2) = N3.frac (12986760348438456552049) (971313059625340502133361) := hBridge9.trans hBridge8
  have hInt11 : (864561993870993249749055667503164128955739302736854545840768174428398315527956341129299785631314174402094350713488522801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (839760355502619336154812936865100618197227173611325483714913207163230785676455323918899930462599377393080701250036290382205233984117328991264161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (369406158724236422685896287109488669823574869663719043229711624150048750904825403217200291677597914896373235249 : Int) * (12986760348438456552049 : Int) * (839760355502619336154812936865100618197227173611325483714913207163230785676455323918899930462599377393080701250036290382205233984117328991264161 : Int) = (4797389254588876391374459882775091241607303639680330595316075595791292856315121843901237394783622792803695152240244650514283689975201 : Int) * 864561993870993249749055667503164128955739302736854545840768174428398315527956341129299785631314174402094350713488522801 * 971313059625340502133361 := rfl
  have hBridge15 : (q11EdgeS000G033082P03LogP5 * (q11EdgeS000G033082P03LogY ^ 2)) = N3.frac (4797389254588876391374459882775091241607303639680330595316075595791292856315121843901237394783622792803695152240244650514283689975201) (839760355502619336154812936865100618197227173611325483714913207163230785676455323918899930462599377393080701250036290382205233984117328991264161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (839760355502619336154812936865100618197227173611325483714913207163230785676455323918899930462599377393080701250036290382205233984117328991264161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (839760355502619336154812936865100618197227173611325483714913207163230785676455323918899930462599377393080701250036290382205233984117328991264161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4797389254588876391374459882775091241607303639680330595316075595791292856315121843901237394783622792803695152240244650514283689975201 : Int) * 839760355502619336154812936865100618197227173611325483714913207163230785676455323918899930462599377393080701250036290382205233984117328991264161 = (4797389254588876391374459882775091241607303639680330595316075595791292856315121843901237394783622792803695152240244650514283689975201 : Int) * 839760355502619336154812936865100618197227173611325483714913207163230785676455323918899930462599377393080701250036290382205233984117328991264161 := rfl
  have hBridge19 : (q11EdgeS000G033082P03LogP5 * (q11EdgeS000G033082P03LogY ^ 2)) = q11EdgeS000G033082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P03LogY ^ 2) 5 q11EdgeS000G033082P03LogP5 q11EdgeS000G033082P03LogP6 q11EdgeS000G033082P03LogP5_exact hBridge19
def q11EdgeS000G033082P03LogPositive : QI := ⟨((1268831134035 : Rat) / 1099511627776), ((158603891755 : Rat) / 137438953472)⟩
theorem q11EdgeS000G033082P03LogPositive_exact : logPos q11EdgeS000G033082P03LogArgument q11EdgeS000G033082P03LogK = q11EdgeS000G033082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G033082P03LogArgument q11EdgeS000G033082P03LogK q11EdgeS000G033082P03LogDown q11EdgeS000G033082P03LogUp q11EdgeS000G033082P03LogY q11EdgeS000G033082P03LogH0 q11EdgeS000G033082P03LogP6 q11EdgeS000G033082P03LogPositive
    q11EdgeS000G033082P03LogDown_exact q11EdgeS000G033082P03LogUp_exact q11EdgeS000G033082P03LogY_exact q11EdgeS000G033082P03LogH0_exact q11EdgeS000G033082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P03LogDown = N3.frac (435796345881) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G033082P03LogUp = N3.frac (871592691763) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G033082P03LogY = N3.frac (-113959468007) (985552159769) := rfl
  have hBridge7 : q11EdgeS000G033082P03LogH0 = N3.frac (39080086107732556568765840895878812391583290892723107156345737271029161642838682666437338821326958453497110074045578056284) (38905289724194696238707505037642385803008268623158454562834567849277924198758035350818490353409137848094245782106983526045) := rfl
  have hBridge8 : q11EdgeS000G033082P03LogP6 = N3.frac (4797389254588876391374459882775091241607303639680330595316075595791292856315121843901237394783622792803695152240244650514283689975201) (839760355502619336154812936865100618197227173611325483714913207163230785676455323918899930462599377393080701250036290382205233984117328991264161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (435796345881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 435796345880 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G033082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (985552159769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 985552159768 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-113959468007 : Int) * 1 < (0 : Int) * 985552159769 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113959468006 rfl
  have hBridge16 : q11EdgeS000G033082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G033082P03LogY) = N3.frac (113959468007) (985552159769) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-113959468007) (985552159769))
  have hInt18 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (38905289724194696238707505037642385803008268623158454562834567849277924198758035350818490353409137848094245782106983526045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38343192314118765212313082366917900972012742518919130864713861062507627461219050567442414769702467898289524971216656189511352812683605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-113959468007 : Int) * (39080086107732556568765840895878812391583290892723107156345737271029161642838682666437338821326958453497110074045578056284 : Int) * (38343192314118765212313082366917900972012742518919130864713861062507627461219050567442414769702467898289524971216656189511352812683605 : Int) = (-4453545822504953435610588541048353738887791194565053399093214793568675234201106417987891366079228611167922112750154453564917743305988 : Int) * 985552159769 * 38905289724194696238707505037642385803008268623158454562834567849277924198758035350818490353409137848094245782106983526045 := rfl
  have hBridge22 : (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogH0) = N3.frac (-4453545822504953435610588541048353738887791194565053399093214793568675234201106417987891366079228611167922112750154453564917743305988) (38343192314118765212313082366917900972012742518919130864713861062507627461219050567442414769702467898289524971216656189511352812683605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (38343192314118765212313082366917900972012742518919130864713861062507627461219050567442414769702467898289524971216656189511352812683605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38343192314118765212313082366917900972012742518919130864713861062507627461219050567442414769702467898289524971216656189511352812683605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4453545822504953435610588541048353738887791194565053399093214793568675234201106417987891366079228611167922112750154453564917743305988 : Int) * (38343192314118765212313082366917900972012742518919130864713861062507627461219050567442414769702467898289524971216656189511352812683605 : Int) = (-8907091645009906871221177082096707477775582389130106798186429587137350468402212835975782732158457222335844225500308907129835486611976 : Int) * 1 * 38343192314118765212313082366917900972012742518919130864713861062507627461219050567442414769702467898289524971216656189511352812683605 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogH0)) = N3.frac (-8907091645009906871221177082096707477775582389130106798186429587137350468402212835975782732158457222335844225500308907129835486611976) (38343192314118765212313082366917900972012742518919130864713861062507627461219050567442414769702467898289524971216656189511352812683605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (839760355502619336154812936865100618197227173611325483714913207163230785676455323918899930462599377393080701250036290382205233984117328991264161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (827627632053989730284036917671581754465774304159777353834061348794104622547221294140510311465998731667545397993486324075811210838062830230439912007155738809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (113959468007 : Int) * (4797389254588876391374459882775091241607303639680330595316075595791292856315121843901237394783622792803695152240244650514283689975201 : Int) * (827627632053989730284036917671581754465774304159777353834061348794104622547221294140510311465998731667545397993486324075811210838062830230439912007155738809 : Int) = (546707927275446637060915371768012980724453426383685290184105580911371302108410775680369910958556290344068687533103154628135408264250824982894407 : Int) * 985552159769 * 839760355502619336154812936865100618197227173611325483714913207163230785676455323918899930462599377393080701250036290382205233984117328991264161 := rfl
  have hBridge32 : ((-q11EdgeS000G033082P03LogY) * q11EdgeS000G033082P03LogP6) = N3.frac (546707927275446637060915371768012980724453426383685290184105580911371302108410775680369910958556290344068687533103154628135408264250824982894407) (827627632053989730284036917671581754465774304159777353834061348794104622547221294140510311465998731667545397993486324075811210838062830230439912007155738809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (985552159769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-113959468007 : Int) * (-113959468007 : Int) * (971313059625340502133361 : Int) = (12986760348438456552049 : Int) * 985552159769 * 985552159769 := rfl
  have hBridge37 : (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogY) = N3.frac (12986760348438456552049) (971313059625340502133361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G033082P03LogY ^ 2) = (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogY) := pow_two q11EdgeS000G033082P03LogY
  have hBridge39 : (q11EdgeS000G033082P03LogY ^ 2) = N3.frac (12986760348438456552049) (971313059625340502133361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 971313059625340502133361 - (12986760348438456552049 : Int) * 1) * (971313059625340502133361 : Int) = (958326299276902045581312 : Int) * 1 * 971313059625340502133361 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G033082P03LogY ^ 2)) = N3.frac (958326299276902045581312) (971313059625340502133361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (827627632053989730284036917671581754465774304159777353834061348794104622547221294140510311465998731667545397993486324075811210838062830230439912007155738809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (971313059625340502133361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (816561990952266446628068260547554475691347195158473404028171868250065478965857725170424143815361937445866918073836491972195465254840387222526904193754595328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (958326299276902045581312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (546707927275446637060915371768012980724453426383685290184105580911371302108410775680369910958556290344068687533103154628135408264250824982894407 : Int) * 971313059625340502133361 * (816561990952266446628068260547554475691347195158473404028171868250065478965857725170424143815361937445866918073836491972195465254840387222526904193754595328 : Int) = (546707927275446637060915371768012980724453426383685290184105580911371302108410775680369910958556290344068687533103154628135408264250824982894407 : Int) * 827627632053989730284036917671581754465774304159777353834061348794104622547221294140510311465998731667545397993486324075811210838062830230439912007155738809 * (958326299276902045581312 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G033082P03LogY) * q11EdgeS000G033082P03LogP6) / ((1 : Rat) - (q11EdgeS000G033082P03LogY ^ 2))) = N3.frac (546707927275446637060915371768012980724453426383685290184105580911371302108410775680369910958556290344068687533103154628135408264250824982894407) (816561990952266446628068260547554475691347195158473404028171868250065478965857725170424143815361937445866918073836491972195465254840387222526904193754595328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (816561990952266446628068260547554475691347195158473404028171868250065478965857725170424143815361937445866918073836491972195465254840387222526904193754595328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (408280995476133223314034130273777237845673597579236702014085934125032739482928862585212071907680968722933459036918245986097732627420193611263452096877297664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (546707927275446637060915371768012980724453426383685290184105580911371302108410775680369910958556290344068687533103154628135408264250824982894407 : Int) * (408280995476133223314034130273777237845673597579236702014085934125032739482928862585212071907680968722933459036918245986097732627420193611263452096877297664 : Int) = (546707927275446637060915371768012980724453426383685290184105580911371302108410775680369910958556290344068687533103154628135408264250824982894407 : Int) * 1 * 816561990952266446628068260547554475691347195158473404028171868250065478965857725170424143815361937445866918073836491972195465254840387222526904193754595328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G033082P03LogY) * q11EdgeS000G033082P03LogP6) / ((1 : Rat) - (q11EdgeS000G033082P03LogY ^ 2)))) = N3.frac (546707927275446637060915371768012980724453426383685290184105580911371302108410775680369910958556290344068687533103154628135408264250824982894407) (408280995476133223314034130273777237845673597579236702014085934125032739482928862585212071907680968722933459036918245986097732627420193611263452096877297664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G033082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G033082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G033082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G033082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((871592691763 : Int) * 549755813888 - (435796345881 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G033082P03LogUp - q11EdgeS000G033082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (871592691762 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (435796345881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (871592691762 : Int) = (1 : Int) * 1099511627776 * (435796345881 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G033082P03LogUp - q11EdgeS000G033082P03LogDown) / q11EdgeS000G033082P03LogDown) = N3.frac (1) (871592691762) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (38343192314118765212313082366917900972012742518919130864713861062507627461219050567442414769702467898289524971216656189511352812683605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (408280995476133223314034130273777237845673597579236702014085934125032739482928862585212071907680968722933459036918245986097732627420193611263452096877297664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2041404977380666116570170651368886189228367987896183510070429670625163697414644312926060359538404843614667295184591229930488663137100968056317260484386488320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8907091645009906871221177082096707477775582389130106798186429587137350468402212835975782732158457222335844225500308907129835486611976 : Int) * 408280995476133223314034130273777237845673597579236702014085934125032739482928862585212071907680968722933459036918245986097732627420193611263452096877297664 - (546707927275446637060915371768012980724453426383685290184105580911371302108410775680369910958556290344068687533103154628135408264250824982894407 : Int) * 38343192314118765212313082366917900972012742518919130864713861062507627461219050567442414769702467898289524971216656189511352812683605) * (2041404977380666116570170651368886189228367987896183510070429670625163697414644312926060359538404843614667295184591229930488663137100968056317260484386488320 : Int) = (-474216676307320082242794830949418543621358659562249217649559130425457214907001126913388387857973713363017671016750592659856677845014071893249543140708971619 : Int) * 38343192314118765212313082366917900972012742518919130864713861062507627461219050567442414769702467898289524971216656189511352812683605 * 408280995476133223314034130273777237845673597579236702014085934125032739482928862585212071907680968722933459036918245986097732627420193611263452096877297664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082P03LogY) * q11EdgeS000G033082P03LogP6) / ((1 : Rat) - (q11EdgeS000G033082P03LogY ^ 2))))) = N3.frac (-474216676307320082242794830949418543621358659562249217649559130425457214907001126913388387857973713363017671016750592659856677845014071893249543140708971619) (2041404977380666116570170651368886189228367987896183510070429670625163697414644312926060359538404843614667295184591229930488663137100968056317260484386488320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G033082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2041404977380666116570170651368886189228367987896183510070429670625163697414644312926060359538404843614667295184591229930488663137100968056317260484386488320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (194683549631182300240532937180412882731282042302721358305972067892567033521141463558774982408371433602778176802119372361229769052229019933349348114432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-474216676307320082242794830949418543621358659562249217649559130425457214907001126913388387857973713363017671016750592659856677845014071893249543140708971619 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2041404977380666116570170651368886189228367987896183510070429670625163697414644312926060359538404843614667295184591229930488663137100968056317260484386488320) * (194683549631182300240532937180412882731282042302721358305972067892567033521141463558774982408371433602778176802119372361229769052229019933349348114432000000000000000000000 : Int) = (224663880595929642830960963912362923844748254559617166404630002744528260007510779404861615284581528288438639495750059026864601960570625175322781023099564381229117793990413 : Int) * 2041404977380666116570170651368886189228367987896183510070429670625163697414644312926060359538404843614667295184591229930488663137100968056317260484386488320 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082P03LogY) * q11EdgeS000G033082P03LogP6) / ((1 : Rat) - (q11EdgeS000G033082P03LogY ^ 2))))) + ((q11EdgeS000G033082P03LogK : Rat) * L2.lo)) = N3.frac (224663880595929642830960963912362923844748254559617166404630002744528260007510779404861615284581528288438639495750059026864601960570625175322781023099564381229117793990413) (194683549631182300240532937180412882731282042302721358305972067892567033521141463558774982408371433602778176802119372361229769052229019933349348114432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (38343192314118765212313082366917900972012742518919130864713861062507627461219050567442414769702467898289524971216656189511352812683605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (408280995476133223314034130273777237845673597579236702014085934125032739482928862585212071907680968722933459036918245986097732627420193611263452096877297664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2041404977380666116570170651368886189228367987896183510070429670625163697414644312926060359538404843614667295184591229930488663137100968056317260484386488320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8907091645009906871221177082096707477775582389130106798186429587137350468402212835975782732158457222335844225500308907129835486611976 : Int) * 408280995476133223314034130273777237845673597579236702014085934125032739482928862585212071907680968722933459036918245986097732627420193611263452096877297664 + (546707927275446637060915371768012980724453426383685290184105580911371302108410775680369910958556290344068687533103154628135408264250824982894407 : Int) * 38343192314118765212313082366917900972012742518919130864713861062507627461219050567442414769702467898289524971216656189511352812683605) * (2041404977380666116570170651368886189228367987896183510070429670625163697414644312926060359538404843614667295184591229930488663137100968056317260484386488320 : Int) = (-474216676301853002970040364578809389903678529755004683385722277523616159097887413892304280101170014253432108113309905784525646298732717810607034890880027549 : Int) * 38343192314118765212313082366917900972012742518919130864713861062507627461219050567442414769702467898289524971216656189511352812683605 * 408280995476133223314034130273777237845673597579236702014085934125032739482928862585212071907680968722933459036918245986097732627420193611263452096877297664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082P03LogY) * q11EdgeS000G033082P03LogP6) / ((1 : Rat) - (q11EdgeS000G033082P03LogY ^ 2))))) = N3.frac (-474216676301853002970040364578809389903678529755004683385722277523616159097887413892304280101170014253432108113309905784525646298732717810607034890880027549) (2041404977380666116570170651368886189228367987896183510070429670625163697414644312926060359538404843614667295184591229930488663137100968056317260484386488320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2041404977380666116570170651368886189228367987896183510070429670625163697414644312926060359538404843614667295184591229930488663137100968056317260484386488320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (871592691762 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (75607591754839485798895209309958747749198814366525315187793691504635692496838678256520754056977957170913603525355230738166246782855591409493231869792092160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-474216676301853002970040364578809389903678529755004683385722277523616159097887413892304280101170014253432108113309905784525646298732717810607034890880027549 : Int) * 871592691762 + (1 : Int) * 2041404977380666116570170651368886189228367987896183510070429670625163697414644312926060359538404843614667295184591229930488663137100968056317260484386488320) * (75607591754839485798895209309958747749198814366525315187793691504635692496838678256520754056977957170913603525355230738166246782855591409493231869792092160 : Int) = (-17563580603685586970504735857146073042870007554321385592174918220929880995770917250426288652712655124751436710686266672663023473627768616300043295233380007 : Int) * 2041404977380666116570170651368886189228367987896183510070429670625163697414644312926060359538404843614667295184591229930488663137100968056317260484386488320 * 871592691762 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082P03LogY) * q11EdgeS000G033082P03LogP6) / ((1 : Rat) - (q11EdgeS000G033082P03LogY ^ 2))))) + ((q11EdgeS000G033082P03LogUp - q11EdgeS000G033082P03LogDown) / q11EdgeS000G033082P03LogDown)) = N3.frac (-17563580603685586970504735857146073042870007554321385592174918220929880995770917250426288652712655124751436710686266672663023473627768616300043295233380007) (75607591754839485798895209309958747749198814366525315187793691504635692496838678256520754056977957170913603525355230738166246782855591409493231869792092160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G033082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (75607591754839485798895209309958747749198814366525315187793691504635692496838678256520754056977957170913603525355230738166246782855591409493231869792092160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7210501838191937045945664340015291953010446011211902159480446958983964204486720872547221570680423466769562103782198976341843298230704441975901782016000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-17563580603685586970504735857146073042870007554321385592174918220929880995770917250426288652712655124751436710686266672663023473627768616300043295233380007 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 75607591754839485798895209309958747749198814366525315187793691504635692496838678256520754056977957170913603525355230738166246782855591409493231869792092160) * (7210501838191937045945664340015291953010446011211902159480446958983964204486720872547221570680423466769562103782198976341843298230704441975901782016000000000000000000000 : Int) = (8320884466543495904620230673736764964461560618892814063454755754875633249274654567667115715577919994235424991982969853177671599570050205482913673670939698297817331669001 : Int) * 75607591754839485798895209309958747749198814366525315187793691504635692496838678256520754056977957170913603525355230738166246782855591409493231869792092160 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082P03LogY) * q11EdgeS000G033082P03LogP6) / ((1 : Rat) - (q11EdgeS000G033082P03LogY ^ 2))))) + ((q11EdgeS000G033082P03LogUp - q11EdgeS000G033082P03LogDown) / q11EdgeS000G033082P03LogDown)) + ((q11EdgeS000G033082P03LogK : Rat) * L2.hi)) = N3.frac (8320884466543495904620230673736764964461560618892814063454755754875633249274654567667115715577919994235424991982969853177671599570050205482913673670939698297817331669001) (7210501838191937045945664340015291953010446011211902159480446958983964204486720872547221570680423466769562103782198976341843298230704441975901782016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (194683549631182300240532937180412882731282042302721358305972067892567033521141463558774982408371433602778176802119372361229769052229019933349348114432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1268831134035 : Int) * 194683549631182300240532937180412882731282042302721358305972067892567033521141463558774982408371433602778176802119372361229769052229019933349348114432000000000000000000000 ≤ (224663880595929642830960963912362923844748254559617166404630002744528260007510779404861615284581528288438639495750059026864601960570625175322781023099564381229117793990413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11258497024918286203458421553815775386700842965290363483772948205356694365763344969816067691219955084138210134377481480434549760842865060661179828617525278845228168511488 rfl
  have hInt115 : (224663880595929642830960963912362923844748254559617166404630002744528260007510779404861615284581528288438639495750059026864601960570625175322781023099564381229117793990413 : Int) * 1099511627776 < ((1268831134035 : Int)+1) * 194683549631182300240532937180412882731282042302721358305972067892567033521141463558774982408371433602778176802119372361229769052229019933349348114432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183425052606264014037074515626597107344581199337430994822199119687210339155378118588958914717151478518639966667741890880795219291386154872688168285814474721154771831488511 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082P03LogY) * q11EdgeS000G033082P03LogP6) / ((1 : Rat) - (q11EdgeS000G033082P03LogY ^ 2))))) + ((q11EdgeS000G033082P03LogK : Rat) * L2.lo))) = N3.frac (1268831134035) 1099511627776 := root129_rdn_cert (1268831134035 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7210501838191937045945664340015291953010446011211902159480446958983964204486720872547221570680423466769562103782198976341843298230704441975901782016000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1268831134040 : Int)-1) * 7210501838191937045945664340015291953010446011211902159480446958983964204486720872547221570680423466769562103782198976341843298230704441975901782016000000000000000000000 < (8320884466543495904620230673736764964461560618892814063454755754875633249274654567667115715577919994235424991982969853177671599570050205482913673670939698297817331669001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1903031041246535464070243271541995040954044030554904157598941554094878365241211236985353228117353468940795125151462759134763806443561508180725420347470771288164349771775 rfl
  have hInt119 : (8320884466543495904620230673736764964461560618892814063454755754875633249274654567667115715577919994235424991982969853177671599570050205482913673670939698297817331669001 : Int) * 1099511627776 ≤ (1268831134040 : Int) * 7210501838191937045945664340015291953010446011211902159480446958983964204486720872547221570680423466769562103782198976341843298230704441975901782016000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5307470796945401581875421068473296912056401980656998001881505404889085839245509635561868342563069997828766978630736217207079491787142933795176361668529228711835650228224 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082P03LogY) * q11EdgeS000G033082P03LogP6) / ((1 : Rat) - (q11EdgeS000G033082P03LogY ^ 2))))) + ((q11EdgeS000G033082P03LogUp - q11EdgeS000G033082P03LogDown) / q11EdgeS000G033082P03LogDown)) + ((q11EdgeS000G033082P03LogK : Rat) * L2.hi))) = N3.frac (1268831134040) 1099511627776 := root129_rup_cert (1268831134040 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G033082P03LogPositive.lo = N3.frac (1268831134035) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G033082P03LogPositive.hi = N3.frac (158603891755) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1268831134035 : Int) * 1099511627776 = (1268831134035 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082P03LogY) * q11EdgeS000G033082P03LogP6) / ((1 : Rat) - (q11EdgeS000G033082P03LogY ^ 2))))) + ((q11EdgeS000G033082P03LogK : Rat) * L2.lo))) = q11EdgeS000G033082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1268831134040 : Int) * 137438953472 = (158603891755 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G033082P03LogY * q11EdgeS000G033082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082P03LogY) * q11EdgeS000G033082P03LogP6) / ((1 : Rat) - (q11EdgeS000G033082P03LogY ^ 2))))) + ((q11EdgeS000G033082P03LogUp - q11EdgeS000G033082P03LogDown) / q11EdgeS000G033082P03LogDown)) + ((q11EdgeS000G033082P03LogK : Rat) * L2.hi))) = q11EdgeS000G033082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G033082P03LogValue : QI := ⟨((1268831134035 : Rat) / 1099511627776), ((158603891755 : Rat) / 137438953472)⟩
theorem q11EdgeS000G033082P03LogValue_exact : logI q11EdgeS000G033082P03LogArgument = q11EdgeS000G033082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G033082P03LogArgument q11EdgeS000G033082P03LogK q11EdgeS000G033082P03LogPositive q11EdgeS000G033082P03LogValue q11EdgeS000G033082P03LogK_exact q11EdgeS000G033082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P03LogArgument = N3.frac (310061101637412232042774267041740532744481) (97785292887795331196318789368216126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97785292887795331196318789368216126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97785292887795331196318789368216126562499 rfl
  have hInt7 : (0 : Int) * 97785292887795331196318789368216126562500 < (310061101637412232042774267041740532744481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310061101637412232042774267041740532744480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G033082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G033082P03LogPositive.lo = N3.frac (1268831134035) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G033082P03LogPositive.hi = N3.frac (158603891755) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G033082P03LogValue.lo = N3.frac (1268831134035) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G033082P03LogValue.hi = N3.frac (158603891755) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1268831134035 : Int) * 1099511627776 = (1268831134035 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G033082P03LogPositive.lo = q11EdgeS000G033082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (158603891755 : Int) * 137438953472 = (158603891755 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G033082P03LogPositive.hi = q11EdgeS000G033082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G033082P03AtanMagnitude : Rat := ((556527498364467224559 : Rat) / 18391443706250000000)
def q11EdgeS000G033082P03AtanReduced : Rat := ((18391443706250000000 : Rat) / 556527498364467224559)
def q11EdgeS000G033082P03AtanRatio : Rat := ((18391443706250000000 : Rat) / 556527498364467224559)
def q11EdgeS000G033082P03AtanDown : Rat := ((36335322631 : Rat) / 1099511627776)
def q11EdgeS000G033082P03AtanUp : Rat := ((4541915329 : Rat) / 137438953472)
def q11EdgeS000G033082P03AtanIndex : Nat := 0
theorem q11EdgeS000G033082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G033082P03AtanArgument = q11EdgeS000G033082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G033082P03AtanArgument = N3.frac (556527498364467224559) (18391443706250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (18391443706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18391443706249999999 rfl
  have hInt5 : (0 : Int) * 18391443706250000000 ≤ (556527498364467224559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556527498364467224559 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G033082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G033082P03AtanMagnitude = N3.frac (556527498364467224559) (18391443706250000000) := rfl
  have hInt8 : (18391443706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18391443706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (556527498364467224559 : Int) * 18391443706250000000 = (556527498364467224559 : Int) * 18391443706250000000 := rfl
  have hBridge11 : q11EdgeS000G033082P03AtanArgument = q11EdgeS000G033082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G033082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G033082P03AtanMagnitude = q11EdgeS000G033082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G033082P03AtanMagnitude = N3.frac (556527498364467224559) (18391443706250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (18391443706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18391443706249999999 rfl
  have hInt5 : (1 : Int) * 18391443706250000000 < (556527498364467224559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 538136054658217224558 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G033082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (18391443706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (556527498364467224559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (556527498364467224559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 18391443706250000000 * (556527498364467224559 : Int) = (18391443706250000000 : Int) * 1 * (556527498364467224559 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G033082P03AtanMagnitude) = N3.frac (18391443706250000000) (556527498364467224559) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G033082P03AtanReduced = N3.frac (18391443706250000000) (556527498364467224559) := rfl
  have hInt14 : (556527498364467224559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (556527498364467224559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (18391443706250000000 : Int) * 556527498364467224559 = (18391443706250000000 : Int) * 556527498364467224559 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G033082P03AtanMagnitude) = q11EdgeS000G033082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G033082P03AtanIndex_exact : atIdx q11EdgeS000G033082P03AtanReduced = q11EdgeS000G033082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G033082P03AtanReduced = N3.frac (18391443706250000000) (556527498364467224559) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (556527498364467224559 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556527498364467224558 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (18391443706250000000 : Int) * 8 < (1 : Int) * 556527498364467224559 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409395948714467224558 rfl
  have hBridge13 : q11EdgeS000G033082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G033082P03AtanIndex]
theorem q11EdgeS000G033082P03AtanRatio_exact : (q11EdgeS000G033082P03AtanReduced - (q11EdgeS000G033082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G033082P03AtanReduced * ((q11EdgeS000G033082P03AtanIndex : Rat) / 4)) = q11EdgeS000G033082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G033082P03AtanReduced = N3.frac (18391443706250000000) (556527498364467224559) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G033082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G033082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G033082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G033082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (556527498364467224559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (556527498364467224559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((18391443706250000000 : Int) * 1 - (0 : Int) * 556527498364467224559) * (556527498364467224559 : Int) = (18391443706250000000 : Int) * 556527498364467224559 * 1 := rfl
  have hBridge16 : (q11EdgeS000G033082P03AtanReduced - ((q11EdgeS000G033082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (18391443706250000000) (556527498364467224559) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (556527498364467224559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18391443706250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 556527498364467224559 * 1 := rfl
  have hBridge22 : (q11EdgeS000G033082P03AtanReduced * ((q11EdgeS000G033082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G033082P03AtanReduced * ((q11EdgeS000G033082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (556527498364467224559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (556527498364467224559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (18391443706250000000 : Int) * 1 * (556527498364467224559 : Int) = (18391443706250000000 : Int) * 556527498364467224559 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G033082P03AtanReduced - ((q11EdgeS000G033082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G033082P03AtanReduced * ((q11EdgeS000G033082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (18391443706250000000) (556527498364467224559) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G033082P03AtanRatio = N3.frac (18391443706250000000) (556527498364467224559) := rfl
  have hInt35 : (556527498364467224559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (556527498364467224559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (18391443706250000000 : Int) * 556527498364467224559 = (18391443706250000000 : Int) * 556527498364467224559 := rfl
  have hBridge38 : ((q11EdgeS000G033082P03AtanReduced - ((q11EdgeS000G033082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G033082P03AtanReduced * ((q11EdgeS000G033082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G033082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G033082P03AtanDown_exact : rdn q11EdgeS000G033082P03AtanRatio = q11EdgeS000G033082P03AtanDown := by
  have hBridge1 : q11EdgeS000G033082P03AtanRatio = N3.frac (18391443706250000000) (556527498364467224559) := rfl
  have hInt2 : 0 < (556527498364467224559 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (36335322631 : Int) * 556527498364467224559 ≤ (18391443706250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 513366454023608305271 rfl
  have hInt4 : (18391443706250000000 : Int) * 1099511627776 < ((36335322631 : Int)+1) * 556527498364467224559 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43161044340858919287 rfl
  have hBridge5 : (rdn q11EdgeS000G033082P03AtanRatio) = N3.frac (36335322631) 1099511627776 := root129_rdn_cert (36335322631 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G033082P03AtanDown = N3.frac (36335322631) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36335322631 : Int) * 1099511627776 = (36335322631 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G033082P03AtanRatio) = q11EdgeS000G033082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G033082P03AtanUp_exact : rup q11EdgeS000G033082P03AtanRatio = q11EdgeS000G033082P03AtanUp := by
  have hBridge1 : q11EdgeS000G033082P03AtanRatio = N3.frac (18391443706250000000) (556527498364467224559) := rfl
  have hInt2 : 0 < (556527498364467224559 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((36335322632 : Int)-1) * 556527498364467224559 < (18391443706250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 513366454023608305270 rfl
  have hInt4 : (18391443706250000000 : Int) * 1099511627776 ≤ (36335322632 : Int) * 556527498364467224559 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43161044340858919288 rfl
  have hBridge5 : (rup q11EdgeS000G033082P03AtanRatio) = N3.frac (36335322632) 1099511627776 := root129_rup_cert (36335322632 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G033082P03AtanUp = N3.frac (4541915329) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36335322632 : Int) * 137438953472 = (4541915329 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G033082P03AtanRatio) = q11EdgeS000G033082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G033082P03AtanH0 : Rat := ((8944240803581161841647347440337703336200841456821574401167749066067680236716116406338351966031454306242226164369711297572213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G033082P03AtanH1 : Rat := ((2465449732363895419879564108516102087925963397510914363095246334791372513226921182507135828526960507 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G033082P03AtanH2 : Rat := ((1223470696324060947506689742081140567541239493168425069965731217920086175893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G033082P03AtanH3 : Rat := ((144565872889489020559984902398487966753067590231775 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G033082P03AtanH4 : Rat := ((13286301714724631174908487 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G033082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G033082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G033082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G033082P03AtanP1 : Rat := ((1320255670698860762161 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G033082P03AtanP2 : Rat := ((1743075036012498668055569770628253809389921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G033082P03AtanP3 : Rat := ((2301304700749122305539321206231864387848515850132861808491579281 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G033082P03AtanP4 : Rat := ((3038310581169973528541984872579873823069872761198588550024002349589287188070216386241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G033082P03AtanP5 : Rat := ((4011346774134008833245740916322851977931479409490816671814806880085800738185683551637054206942576413826801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G033082P03AtanP6 : Rat := ((5296003325690007365786136082078665726623281420706882576245058329583109854341623458836981822049122977075860788339650285508476961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G033082P03AtanH6_exact : hsum (-q11EdgeS000G033082P03AtanDown ^ 2) 6 0 = q11EdgeS000G033082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G033082P03AtanDown = N3.frac (36335322631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36335322631 : Int) * (36335322631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1320255670698860762161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanDown) = N3.frac (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P03AtanDown ^ 2) = (q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanDown) := pow_two q11EdgeS000G033082P03AtanDown
  have hBridge8 : (q11EdgeS000G033082P03AtanDown ^ 2) = N3.frac (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P03AtanDown ^ 2)) = N3.frac (-1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G033082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G033082P03AtanH5_exact : hsum (-q11EdgeS000G033082P03AtanDown ^ 2) 5 1 = q11EdgeS000G033082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G033082P03AtanDown = N3.frac (36335322631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36335322631 : Int) * (36335322631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1320255670698860762161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanDown) = N3.frac (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P03AtanDown ^ 2) = (q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanDown) := pow_two q11EdgeS000G033082P03AtanDown
  have hBridge8 : (q11EdgeS000G033082P03AtanDown ^ 2) = N3.frac (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P03AtanDown ^ 2)) = N3.frac (-1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1320255670698860762161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P03AtanDown ^ 2)) * q11EdgeS000G033082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G033082P03AtanDown ^ 2)) * q11EdgeS000G033082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G033082P03AtanDown ^ 2)) * q11EdgeS000G033082P03AtanH6)) = q11EdgeS000G033082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P03AtanDown ^ 2) 5 0 q11EdgeS000G033082P03AtanH6 q11EdgeS000G033082P03AtanH5 q11EdgeS000G033082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_18d2014ead7c3343 : q11EdgeS000G033082P03AtanH4 = N3.frac (13286301714724631174908487) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G033082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P03AtanH4_exact : hsum (-q11EdgeS000G033082P03AtanDown ^ 2) 4 2 = q11EdgeS000G033082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G033082P03AtanDown = N3.frac (36335322631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36335322631 : Int) * (36335322631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1320255670698860762161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanDown) = N3.frac (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P03AtanDown ^ 2) = (q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanDown) := pow_two q11EdgeS000G033082P03AtanDown
  have hBridge8 : (q11EdgeS000G033082P03AtanDown ^ 2) = N3.frac (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P03AtanDown ^ 2)) = N3.frac (-1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P03AtanH4 = N3.frac (13286301714724631174908487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_18d2014ead7c3343
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1320255670698860762161 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1320255670698860762161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P03AtanDown ^ 2)) * q11EdgeS000G033082P03AtanH5) = N3.frac (-1320255670698860762161) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1320255670698860762161 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13286301714724631174908487 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G033082P03AtanDown ^ 2)) * q11EdgeS000G033082P03AtanH5)) = N3.frac (13286301714724631174908487) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13286301714724631174908487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13286301714724631174908487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G033082P03AtanDown ^ 2)) * q11EdgeS000G033082P03AtanH5)) = q11EdgeS000G033082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P03AtanDown ^ 2) 4 1 q11EdgeS000G033082P03AtanH5 q11EdgeS000G033082P03AtanH4 q11EdgeS000G033082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7e6bf8e4771c2443 : q11EdgeS000G033082P03AtanH3 = N3.frac (144565872889489020559984902398487966753067590231775) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G033082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P03AtanH3_exact : hsum (-q11EdgeS000G033082P03AtanDown ^ 2) 3 3 = q11EdgeS000G033082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G033082P03AtanDown = N3.frac (36335322631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36335322631 : Int) * (36335322631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1320255670698860762161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanDown) = N3.frac (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P03AtanDown ^ 2) = (q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanDown) := pow_two q11EdgeS000G033082P03AtanDown
  have hBridge8 : (q11EdgeS000G033082P03AtanDown ^ 2) = N3.frac (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P03AtanDown ^ 2)) = N3.frac (-1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P03AtanH3 = N3.frac (144565872889489020559984902398487966753067590231775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7e6bf8e4771c2443
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P03AtanH4 = N3.frac (13286301714724631174908487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_18d2014ead7c3343
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1320255670698860762161 : Int) * (13286301714724631174908487 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-17541315181481191739985148632007456124247360407 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P03AtanDown ^ 2)) * q11EdgeS000G033082P03AtanH4) = N3.frac (-17541315181481191739985148632007456124247360407) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-17541315181481191739985148632007456124247360407 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144565872889489020559984902398487966753067590231775 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G033082P03AtanDown ^ 2)) * q11EdgeS000G033082P03AtanH4)) = N3.frac (144565872889489020559984902398487966753067590231775) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144565872889489020559984902398487966753067590231775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144565872889489020559984902398487966753067590231775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G033082P03AtanDown ^ 2)) * q11EdgeS000G033082P03AtanH4)) = q11EdgeS000G033082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P03AtanDown ^ 2) 3 2 q11EdgeS000G033082P03AtanH4 q11EdgeS000G033082P03AtanH3 q11EdgeS000G033082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_360c8f643d9a0ee8 : q11EdgeS000G033082P03AtanH2 = N3.frac (1223470696324060947506689742081140567541239493168425069965731217920086175893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G033082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P03AtanH2_exact : hsum (-q11EdgeS000G033082P03AtanDown ^ 2) 2 4 = q11EdgeS000G033082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G033082P03AtanDown = N3.frac (36335322631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36335322631 : Int) * (36335322631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1320255670698860762161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanDown) = N3.frac (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P03AtanDown ^ 2) = (q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanDown) := pow_two q11EdgeS000G033082P03AtanDown
  have hBridge8 : (q11EdgeS000G033082P03AtanDown ^ 2) = N3.frac (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P03AtanDown ^ 2)) = N3.frac (-1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P03AtanH2 = N3.frac (1223470696324060947506689742081140567541239493168425069965731217920086175893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_360c8f643d9a0ee8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P03AtanH3 = N3.frac (144565872889489020559984902398487966753067590231775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7e6bf8e4771c2443
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1320255670698860762161 : Int) * (144565872889489020559984902398487966753067590231775 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-190863913471878578907085186740392785441369473275773602508375915139865775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P03AtanDown ^ 2)) * q11EdgeS000G033082P03AtanH3) = N3.frac (-190863913471878578907085186740392785441369473275773602508375915139865775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-190863913471878578907085186740392785441369473275773602508375915139865775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223470696324060947506689742081140567541239493168425069965731217920086175893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G033082P03AtanDown ^ 2)) * q11EdgeS000G033082P03AtanH3)) = N3.frac (1223470696324060947506689742081140567541239493168425069965731217920086175893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223470696324060947506689742081140567541239493168425069965731217920086175893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223470696324060947506689742081140567541239493168425069965731217920086175893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G033082P03AtanDown ^ 2)) * q11EdgeS000G033082P03AtanH3)) = q11EdgeS000G033082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P03AtanDown ^ 2) 2 3 q11EdgeS000G033082P03AtanH3 q11EdgeS000G033082P03AtanH2 q11EdgeS000G033082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_188ed233133598d7 : q11EdgeS000G033082P03AtanH1 = N3.frac (2465449732363895419879564108516102087925963397510914363095246334791372513226921182507135828526960507) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G033082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P03AtanH1_exact : hsum (-q11EdgeS000G033082P03AtanDown ^ 2) 1 5 = q11EdgeS000G033082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G033082P03AtanDown = N3.frac (36335322631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36335322631 : Int) * (36335322631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1320255670698860762161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanDown) = N3.frac (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P03AtanDown ^ 2) = (q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanDown) := pow_two q11EdgeS000G033082P03AtanDown
  have hBridge8 : (q11EdgeS000G033082P03AtanDown ^ 2) = N3.frac (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P03AtanDown ^ 2)) = N3.frac (-1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P03AtanH1 = N3.frac (2465449732363895419879564108516102087925963397510914363095246334791372513226921182507135828526960507) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_188ed233133598d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P03AtanH2 = N3.frac (1223470696324060947506689742081140567541239493168425069965731217920086175893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_360c8f643d9a0ee8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1320255670698860762161 : Int) * (1223470696324060947506689742081140567541239493168425069965731217920086175893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1615294124755725286685962109730604440160325811019586193586722243291270049718652769385381884784773 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P03AtanDown ^ 2)) * q11EdgeS000G033082P03AtanH2) = N3.frac (-1615294124755725286685962109730604440160325811019586193586722243291270049718652769385381884784773) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1615294124755725286685962109730604440160325811019586193586722243291270049718652769385381884784773 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465449732363895419879564108516102087925963397510914363095246334791372513226921182507135828526960507 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G033082P03AtanDown ^ 2)) * q11EdgeS000G033082P03AtanH2)) = N3.frac (2465449732363895419879564108516102087925963397510914363095246334791372513226921182507135828526960507) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465449732363895419879564108516102087925963397510914363095246334791372513226921182507135828526960507 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465449732363895419879564108516102087925963397510914363095246334791372513226921182507135828526960507 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G033082P03AtanDown ^ 2)) * q11EdgeS000G033082P03AtanH2)) = q11EdgeS000G033082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P03AtanDown ^ 2) 1 4 q11EdgeS000G033082P03AtanH2 q11EdgeS000G033082P03AtanH1 q11EdgeS000G033082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f9afff02fe9f4f3c : q11EdgeS000G033082P03AtanH0 = N3.frac (8944240803581161841647347440337703336200841456821574401167749066067680236716116406338351966031454306242226164369711297572213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G033082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P03AtanH0_exact : hsum (-q11EdgeS000G033082P03AtanDown ^ 2) 0 6 = q11EdgeS000G033082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G033082P03AtanDown = N3.frac (36335322631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36335322631 : Int) * (36335322631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1320255670698860762161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanDown) = N3.frac (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P03AtanDown ^ 2) = (q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanDown) := pow_two q11EdgeS000G033082P03AtanDown
  have hBridge8 : (q11EdgeS000G033082P03AtanDown ^ 2) = N3.frac (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P03AtanDown ^ 2)) = N3.frac (-1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P03AtanH0 = N3.frac (8944240803581161841647347440337703336200841456821574401167749066067680236716116406338351966031454306242226164369711297572213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f9afff02fe9f4f3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P03AtanH1 = N3.frac (2465449732363895419879564108516102087925963397510914363095246334791372513226921182507135828526960507) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_188ed233133598d7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1320255670698860762161 : Int) * (2465449732363895419879564108516102087925963397510914363095246334791372513226921182507135828526960507 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3255023989976421510412490652732808351589115331685070790485604345663773572238333053369183084223279683178326515858766975627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P03AtanDown ^ 2)) * q11EdgeS000G033082P03AtanH1) = N3.frac (-3255023989976421510412490652732808351589115331685070790485604345663773572238333053369183084223279683178326515858766975627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3255023989976421510412490652732808351589115331685070790485604345663773572238333053369183084223279683178326515858766975627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944240803581161841647347440337703336200841456821574401167749066067680236716116406338351966031454306242226164369711297572213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G033082P03AtanDown ^ 2)) * q11EdgeS000G033082P03AtanH1)) = N3.frac (8944240803581161841647347440337703336200841456821574401167749066067680236716116406338351966031454306242226164369711297572213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944240803581161841647347440337703336200841456821574401167749066067680236716116406338351966031454306242226164369711297572213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944240803581161841647347440337703336200841456821574401167749066067680236716116406338351966031454306242226164369711297572213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G033082P03AtanDown ^ 2)) * q11EdgeS000G033082P03AtanH1)) = q11EdgeS000G033082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P03AtanDown ^ 2) 0 5 q11EdgeS000G033082P03AtanH1 q11EdgeS000G033082P03AtanH0 q11EdgeS000G033082P03AtanH1_exact hBridge33
theorem q11EdgeS000G033082P03AtanP0_exact : (q11EdgeS000G033082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G033082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G033082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G033082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_71d4de73549e598d : q11EdgeS000G033082P03AtanP1 = N3.frac (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G033082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P03AtanP1_exact : (q11EdgeS000G033082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G033082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G033082P03AtanP1 = N3.frac (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_71d4de73549e598d
  have hBridge2 : q11EdgeS000G033082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G033082P03AtanDown = N3.frac (36335322631) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36335322631 : Int) * (36335322631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1320255670698860762161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanDown) = N3.frac (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P03AtanDown ^ 2) = (q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanDown) := pow_two q11EdgeS000G033082P03AtanDown
  have hBridge10 : (q11EdgeS000G033082P03AtanDown ^ 2) = N3.frac (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1320255670698860762161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1320255670698860762161 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P03AtanP0 * (q11EdgeS000G033082P03AtanDown ^ 2)) = N3.frac (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1320255670698860762161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1320255670698860762161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P03AtanP0 * (q11EdgeS000G033082P03AtanDown ^ 2)) = q11EdgeS000G033082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P03AtanDown ^ 2) 0 q11EdgeS000G033082P03AtanP0 q11EdgeS000G033082P03AtanP1 q11EdgeS000G033082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_75953037d15cfa54 : q11EdgeS000G033082P03AtanP2 = N3.frac (1743075036012498668055569770628253809389921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G033082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P03AtanP2_exact : (q11EdgeS000G033082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G033082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G033082P03AtanP2 = N3.frac (1743075036012498668055569770628253809389921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_75953037d15cfa54
  have hBridge2 : q11EdgeS000G033082P03AtanP1 = N3.frac (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_71d4de73549e598d
  have hBridge3 : q11EdgeS000G033082P03AtanDown = N3.frac (36335322631) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36335322631 : Int) * (36335322631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1320255670698860762161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanDown) = N3.frac (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P03AtanDown ^ 2) = (q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanDown) := pow_two q11EdgeS000G033082P03AtanDown
  have hBridge10 : (q11EdgeS000G033082P03AtanDown ^ 2) = N3.frac (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1320255670698860762161 : Int) * (1320255670698860762161 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1743075036012498668055569770628253809389921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P03AtanP1 * (q11EdgeS000G033082P03AtanDown ^ 2)) = N3.frac (1743075036012498668055569770628253809389921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1743075036012498668055569770628253809389921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1743075036012498668055569770628253809389921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P03AtanP1 * (q11EdgeS000G033082P03AtanDown ^ 2)) = q11EdgeS000G033082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P03AtanDown ^ 2) 1 q11EdgeS000G033082P03AtanP1 q11EdgeS000G033082P03AtanP2 q11EdgeS000G033082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_da2944d4a2190a4b : q11EdgeS000G033082P03AtanP3 = N3.frac (2301304700749122305539321206231864387848515850132861808491579281) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G033082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P03AtanP3_exact : (q11EdgeS000G033082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G033082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G033082P03AtanP3 = N3.frac (2301304700749122305539321206231864387848515850132861808491579281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da2944d4a2190a4b
  have hBridge2 : q11EdgeS000G033082P03AtanP2 = N3.frac (1743075036012498668055569770628253809389921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_75953037d15cfa54
  have hBridge3 : q11EdgeS000G033082P03AtanDown = N3.frac (36335322631) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36335322631 : Int) * (36335322631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1320255670698860762161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanDown) = N3.frac (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P03AtanDown ^ 2) = (q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanDown) := pow_two q11EdgeS000G033082P03AtanDown
  have hBridge10 : (q11EdgeS000G033082P03AtanDown ^ 2) = N3.frac (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1743075036012498668055569770628253809389921 : Int) * (1320255670698860762161 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2301304700749122305539321206231864387848515850132861808491579281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P03AtanP2 * (q11EdgeS000G033082P03AtanDown ^ 2)) = N3.frac (2301304700749122305539321206231864387848515850132861808491579281) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2301304700749122305539321206231864387848515850132861808491579281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2301304700749122305539321206231864387848515850132861808491579281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P03AtanP2 * (q11EdgeS000G033082P03AtanDown ^ 2)) = q11EdgeS000G033082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P03AtanDown ^ 2) 2 q11EdgeS000G033082P03AtanP2 q11EdgeS000G033082P03AtanP3 q11EdgeS000G033082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bdf3caeda6db1327 : q11EdgeS000G033082P03AtanP4 = N3.frac (3038310581169973528541984872579873823069872761198588550024002349589287188070216386241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G033082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P03AtanP4_exact : (q11EdgeS000G033082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G033082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G033082P03AtanP4 = N3.frac (3038310581169973528541984872579873823069872761198588550024002349589287188070216386241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bdf3caeda6db1327
  have hBridge2 : q11EdgeS000G033082P03AtanP3 = N3.frac (2301304700749122305539321206231864387848515850132861808491579281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da2944d4a2190a4b
  have hBridge3 : q11EdgeS000G033082P03AtanDown = N3.frac (36335322631) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36335322631 : Int) * (36335322631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1320255670698860762161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanDown) = N3.frac (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P03AtanDown ^ 2) = (q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanDown) := pow_two q11EdgeS000G033082P03AtanDown
  have hBridge10 : (q11EdgeS000G033082P03AtanDown ^ 2) = N3.frac (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2301304700749122305539321206231864387848515850132861808491579281 : Int) * (1320255670698860762161 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3038310581169973528541984872579873823069872761198588550024002349589287188070216386241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P03AtanP3 * (q11EdgeS000G033082P03AtanDown ^ 2)) = N3.frac (3038310581169973528541984872579873823069872761198588550024002349589287188070216386241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3038310581169973528541984872579873823069872761198588550024002349589287188070216386241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3038310581169973528541984872579873823069872761198588550024002349589287188070216386241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P03AtanP3 * (q11EdgeS000G033082P03AtanDown ^ 2)) = q11EdgeS000G033082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P03AtanDown ^ 2) 3 q11EdgeS000G033082P03AtanP3 q11EdgeS000G033082P03AtanP4 q11EdgeS000G033082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_09b151838dbc5fc5 : q11EdgeS000G033082P03AtanP5 = N3.frac (4011346774134008833245740916322851977931479409490816671814806880085800738185683551637054206942576413826801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G033082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P03AtanP5_exact : (q11EdgeS000G033082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G033082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G033082P03AtanP5 = N3.frac (4011346774134008833245740916322851977931479409490816671814806880085800738185683551637054206942576413826801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_09b151838dbc5fc5
  have hBridge2 : q11EdgeS000G033082P03AtanP4 = N3.frac (3038310581169973528541984872579873823069872761198588550024002349589287188070216386241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bdf3caeda6db1327
  have hBridge3 : q11EdgeS000G033082P03AtanDown = N3.frac (36335322631) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36335322631 : Int) * (36335322631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1320255670698860762161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanDown) = N3.frac (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P03AtanDown ^ 2) = (q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanDown) := pow_two q11EdgeS000G033082P03AtanDown
  have hBridge10 : (q11EdgeS000G033082P03AtanDown ^ 2) = N3.frac (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3038310581169973528541984872579873823069872761198588550024002349589287188070216386241 : Int) * (1320255670698860762161 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4011346774134008833245740916322851977931479409490816671814806880085800738185683551637054206942576413826801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P03AtanP4 * (q11EdgeS000G033082P03AtanDown ^ 2)) = N3.frac (4011346774134008833245740916322851977931479409490816671814806880085800738185683551637054206942576413826801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4011346774134008833245740916322851977931479409490816671814806880085800738185683551637054206942576413826801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4011346774134008833245740916322851977931479409490816671814806880085800738185683551637054206942576413826801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P03AtanP4 * (q11EdgeS000G033082P03AtanDown ^ 2)) = q11EdgeS000G033082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P03AtanDown ^ 2) 4 q11EdgeS000G033082P03AtanP4 q11EdgeS000G033082P03AtanP5 q11EdgeS000G033082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8c81967ae191419e : q11EdgeS000G033082P03AtanP6 = N3.frac (5296003325690007365786136082078665726623281420706882576245058329583109854341623458836981822049122977075860788339650285508476961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G033082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P03AtanP6_exact : (q11EdgeS000G033082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G033082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G033082P03AtanP6 = N3.frac (5296003325690007365786136082078665726623281420706882576245058329583109854341623458836981822049122977075860788339650285508476961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8c81967ae191419e
  have hBridge2 : q11EdgeS000G033082P03AtanP5 = N3.frac (4011346774134008833245740916322851977931479409490816671814806880085800738185683551637054206942576413826801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_09b151838dbc5fc5
  have hBridge3 : q11EdgeS000G033082P03AtanDown = N3.frac (36335322631) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36335322631 : Int) * (36335322631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1320255670698860762161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanDown) = N3.frac (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P03AtanDown ^ 2) = (q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanDown) := pow_two q11EdgeS000G033082P03AtanDown
  have hBridge10 : (q11EdgeS000G033082P03AtanDown ^ 2) = N3.frac (1320255670698860762161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4011346774134008833245740916322851977931479409490816671814806880085800738185683551637054206942576413826801 : Int) * (1320255670698860762161 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5296003325690007365786136082078665726623281420706882576245058329583109854341623458836981822049122977075860788339650285508476961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P03AtanP5 * (q11EdgeS000G033082P03AtanDown ^ 2)) = N3.frac (5296003325690007365786136082078665726623281420706882576245058329583109854341623458836981822049122977075860788339650285508476961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5296003325690007365786136082078665726623281420706882576245058329583109854341623458836981822049122977075860788339650285508476961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5296003325690007365786136082078665726623281420706882576245058329583109854341623458836981822049122977075860788339650285508476961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P03AtanP5 * (q11EdgeS000G033082P03AtanDown ^ 2)) = q11EdgeS000G033082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P03AtanDown ^ 2) 5 q11EdgeS000G033082P03AtanP5 q11EdgeS000G033082P03AtanP6 q11EdgeS000G033082P03AtanP5_exact hBridge19
def q11EdgeS000G033082P03AtanSeries : QI := ⟨((5107583899600097923321542931416667045078583073244821502138634525653478019534562722495767178215557082373113367857732178298121483202619600235486868134830707217249 : Rat) / (45045 * 2 ^ 520)), ((5107583899740717088104080488671253133411853649927413516426070859101766618637257383379879982594597120756886349689995774825826312166042002120236504591574800624799 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G033082P03AtanShifted : QI := ⟨((5107583899600097923321542931416667045078583073244821502138634525653478019534562722495767178215557082373113367857732178298121483202619600235486868134830707217249 : Rat) / (45045 * 2 ^ 520)), ((5107583899740717088104080488671253133411853649927413516426070859101766618637257383379879982594597120756886349689995774825826312166042002120236504591574800624799 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G033082P03AtanPositive : QI := ⟨((4534855164010643447882256985295383975798044505559681409973360472691133412018328091001078337088756059150086403756814046638816428873691528599085921163004048081916607512103030557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4534855164013325545613954059875691829017299378461963083556719058357516708594220132725886930574004788484982963078527525635094917220363501637005061718011261368486078733281718499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G033082P03AtanValue : QI := ⟨((105674170127 : Rat) / 68719476736), ((845393361017 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_742b86aa6efbcef7 : q11EdgeS000G033082P03AtanSeries.lo = N3.frac (5107583899600097923321542931416667045078583073244821502138634525653478019534562722495767178215557082373113367857732178298121483202619600235486868134830707217249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G033082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f4202c1a15b2923f : q11EdgeS000G033082P03AtanSeries.hi = N3.frac (5107583899740717088104080488671253133411853649927413516426070859101766618637257383379879982594597120756886349689995774825826312166042002120236504591574800624799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G033082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P03AtanSeries_exact : atser q11EdgeS000G033082P03AtanRatio = q11EdgeS000G033082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G033082P03AtanRatio q11EdgeS000G033082P03AtanDown q11EdgeS000G033082P03AtanUp q11EdgeS000G033082P03AtanH0 q11EdgeS000G033082P03AtanP6 q11EdgeS000G033082P03AtanSeries
    q11EdgeS000G033082P03AtanDown_exact q11EdgeS000G033082P03AtanUp_exact q11EdgeS000G033082P03AtanH0_exact q11EdgeS000G033082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P03AtanDown = N3.frac (36335322631) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G033082P03AtanUp = N3.frac (4541915329) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G033082P03AtanH0 = N3.frac (8944240803581161841647347440337703336200841456821574401167749066067680236716116406338351966031454306242226164369711297572213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f9afff02fe9f4f3c
  have hBridge7 : q11EdgeS000G033082P03AtanP6 = N3.frac (5296003325690007365786136082078665726623281420706882576245058329583109854341623458836981822049122977075860788339650285508476961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8c81967ae191419e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (36335322631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36335322631 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G033082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (36335322631 : Int) * (8944240803581161841647347440337703336200841456821574401167749066067680236716116406338351966031454306242226164369711297572213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (324991875287476215710082501770022474314422636147291961667800785467618095882822541581656312034586044911445564918043096761612006375652403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanH0) = N3.frac (324991875287476215710082501770022474314422636147291961667800785467618095882822541581656312034586044911445564918043096761612006375652403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (36335322631 : Int) * (5296003325690007365786136082078665726623281420706882576245058329583109854341623458836981822049122977075860788339650285508476961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (192431989493795388328605685489198616298858976617292622490096650924816228285818304469159882538437112902646618706363195933661774263365404391 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanP6) = N3.frac (192431989493795388328605685489198616298858976617292622490096650924816228285818304469159882538437112902646618706363195933661774263365404391) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (192431989493795388328605685489198616298858976617292622490096650924816228285818304469159882538437112902646618706363195933661774263365404391 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (192431989493795388328605685489198616298858976617292622490096650924816228285818304469159882538437112902646618706363195933661774263365404391 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanP6) / (13 : Rat)) = N3.frac (192431989493795388328605685489198616298858976617292622490096650924816228285818304469159882538437112902646618706363195933661774263365404391) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((324991875287476215710082501770022474314422636147291961667800785467618095882822541581656312034586044911445564918043096761612006375652403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (192431989493795388328605685489198616298858976617292622490096650924816228285818304469159882538437112902646618706363195933661774263365404391 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5107583899600097923321542931416667045078583073244821502138634525653478019534562722495767178215557082373113367857732178298121483202619600235486868134830707217249 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanH0) - ((q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanP6) / (13 : Rat))) = N3.frac (5107583899600097923321542931416667045078583073244821502138634525653478019534562722495767178215557082373113367857732178298121483202619600235486868134830707217249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((324991875287476215710082501770022474314422636147291961667800785467618095882822541581656312034586044911445564918043096761612006375652403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (192431989493795388328605685489198616298858976617292622490096650924816228285818304469159882538437112902646618706363195933661774263365404391 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5107583899600097924655096618608669086195820473684967913089727233611315893390932513404743640236277932344391353849101370713462550837716548055762963779952959646879 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanH0) + ((q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanP6) / (13 : Rat))) = N3.frac (5107583899600097924655096618608669086195820473684967913089727233611315893390932513404743640236277932344391353849101370713462550837716548055762963779952959646879) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4541915329 : Int) * 1099511627776 - (36335322631 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G033082P03AtanUp - q11EdgeS000G033082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5107583899600097924655096618608669086195820473684967913089727233611315893390932513404743640236277932344391353849101370713462550837716548055762963779952959646879 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5107583899740717088104080488671253133411853649927413516426070859101766618637257383379879982594597120756886349689995774825826312166042002120236504591574800624799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanH0) + ((q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G033082P03AtanUp - q11EdgeS000G033082P03AtanDown)) = N3.frac (5107583899740717088104080488671253133411853649927413516426070859101766618637257383379879982594597120756886349689995774825826312166042002120236504591574800624799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G033082P03AtanSeries.lo = N3.frac (5107583899600097923321542931416667045078583073244821502138634525653478019534562722495767178215557082373113367857732178298121483202619600235486868134830707217249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_742b86aa6efbcef7
  have hBridge52 : q11EdgeS000G033082P03AtanSeries.hi = N3.frac (5107583899740717088104080488671253133411853649927413516426070859101766618637257383379879982594597120756886349689995774825826312166042002120236504591574800624799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4202c1a15b2923f
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5107583899600097923321542931416667045078583073244821502138634525653478019534562722495767178215557082373113367857732178298121483202619600235486868134830707217249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5107583899600097923321542931416667045078583073244821502138634525653478019534562722495767178215557082373113367857732178298121483202619600235486868134830707217249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanH0) - ((q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanP6) / (13 : Rat))) = q11EdgeS000G033082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5107583899740717088104080488671253133411853649927413516426070859101766618637257383379879982594597120756886349689995774825826312166042002120236504591574800624799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5107583899740717088104080488671253133411853649927413516426070859101766618637257383379879982594597120756886349689995774825826312166042002120236504591574800624799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanH0) + ((q11EdgeS000G033082P03AtanDown * q11EdgeS000G033082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G033082P03AtanUp - q11EdgeS000G033082P03AtanDown)) = q11EdgeS000G033082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_61d63424e8021190 : q11EdgeS000G033082P03AtanShifted.lo = N3.frac (5107583899600097923321542931416667045078583073244821502138634525653478019534562722495767178215557082373113367857732178298121483202619600235486868134830707217249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G033082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e379288c42353169 : q11EdgeS000G033082P03AtanShifted.hi = N3.frac (5107583899740717088104080488671253133411853649927413516426070859101766618637257383379879982594597120756886349689995774825826312166042002120236504591574800624799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G033082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P03AtanShifted_exact : atanS q11EdgeS000G033082P03AtanReduced = q11EdgeS000G033082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G033082P03AtanReduced q11EdgeS000G033082P03AtanRatio q11EdgeS000G033082P03AtanIndex q11EdgeS000G033082P03AtanSeries q11EdgeS000G033082P03AtanShifted
    q11EdgeS000G033082P03AtanIndex_exact q11EdgeS000G033082P03AtanRatio_exact q11EdgeS000G033082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P03AtanSeries.lo = N3.frac (5107583899600097923321542931416667045078583073244821502138634525653478019534562722495767178215557082373113367857732178298121483202619600235486868134830707217249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_742b86aa6efbcef7
  have hBridge5 : q11EdgeS000G033082P03AtanSeries.hi = N3.frac (5107583899740717088104080488671253133411853649927413516426070859101766618637257383379879982594597120756886349689995774825826312166042002120236504591574800624799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4202c1a15b2923f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5107583899600097923321542931416667045078583073244821502138634525653478019534562722495767178215557082373113367857732178298121483202619600235486868134830707217249 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5107583899600097923321542931416667045078583073244821502138634525653478019534562722495767178215557082373113367857732178298121483202619600235486868134830707217249 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G033082P03AtanSeries.lo) = N3.frac (5107583899600097923321542931416667045078583073244821502138634525653478019534562722495767178215557082373113367857732178298121483202619600235486868134830707217249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5107583899740717088104080488671253133411853649927413516426070859101766618637257383379879982594597120756886349689995774825826312166042002120236504591574800624799 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5107583899740717088104080488671253133411853649927413516426070859101766618637257383379879982594597120756886349689995774825826312166042002120236504591574800624799 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G033082P03AtanSeries.hi) = N3.frac (5107583899740717088104080488671253133411853649927413516426070859101766618637257383379879982594597120756886349689995774825826312166042002120236504591574800624799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G033082P03AtanShifted.lo = N3.frac (5107583899600097923321542931416667045078583073244821502138634525653478019534562722495767178215557082373113367857732178298121483202619600235486868134830707217249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61d63424e8021190
  have hBridge17 : q11EdgeS000G033082P03AtanShifted.hi = N3.frac (5107583899740717088104080488671253133411853649927413516426070859101766618637257383379879982594597120756886349689995774825826312166042002120236504591574800624799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e379288c42353169
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (5107583899600097923321542931416667045078583073244821502138634525653478019534562722495767178215557082373113367857732178298121483202619600235486868134830707217249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5107583899600097923321542931416667045078583073244821502138634525653478019534562722495767178215557082373113367857732178298121483202619600235486868134830707217249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G033082P03AtanSeries.lo) = q11EdgeS000G033082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (5107583899740717088104080488671253133411853649927413516426070859101766618637257383379879982594597120756886349689995774825826312166042002120236504591574800624799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5107583899740717088104080488671253133411853649927413516426070859101766618637257383379879982594597120756886349689995774825826312166042002120236504591574800624799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G033082P03AtanSeries.hi) = q11EdgeS000G033082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G033082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_dcfe67610478dfc7 : q11EdgeS000G033082P03AtanPositive.lo = N3.frac (4534855164010643447882256985295383975798044505559681409973360472691133412018328091001078337088756059150086403756814046638816428873691528599085921163004048081916607512103030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G033082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_406c38c094ef6058 : q11EdgeS000G033082P03AtanPositive.hi = N3.frac (4534855164013325545613954059875691829017299378461963083556719058357516708594220132725886930574004788484982963078527525635094917220363501637005061718011261368486078733281718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G033082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P03AtanPositive_exact : atanP q11EdgeS000G033082P03AtanMagnitude = q11EdgeS000G033082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G033082P03AtanMagnitude q11EdgeS000G033082P03AtanReduced q11EdgeS000G033082P03AtanShifted q11EdgeS000G033082P03AtanPositive
    q11EdgeS000G033082P03AtanReduced_exact q11EdgeS000G033082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P03AtanMagnitude = N3.frac (556527498364467224559) (18391443706250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (18391443706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18391443706249999999 rfl
  have hInt7 : (1 : Int) * 18391443706250000000 < (556527498364467224559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 538136054658217224558 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G033082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G033082P03AtanShifted.lo = N3.frac (5107583899600097923321542931416667045078583073244821502138634525653478019534562722495767178215557082373113367857732178298121483202619600235486868134830707217249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61d63424e8021190
  have hBridge24 : q11EdgeS000G033082P03AtanShifted.hi = N3.frac (5107583899740717088104080488671253133411853649927413516426070859101766618637257383379879982594597120756886349689995774825826312166042002120236504591574800624799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e379288c42353169
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5107583899740717088104080488671253133411853649927413516426070859101766618637257383379879982594597120756886349689995774825826312166042002120236504591574800624799 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4534855164010643447882256985295383975798044505559681409973360472691133412018328091001078337088756059150086403756814046638816428873691528599085921163004048081916607512103030557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G033082P03AtanShifted.hi) = N3.frac (4534855164010643447882256985295383975798044505559681409973360472691133412018328091001078337088756059150086403756814046638816428873691528599085921163004048081916607512103030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5107583899600097923321542931416667045078583073244821502138634525653478019534562722495767178215557082373113367857732178298121483202619600235486868134830707217249 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4534855164013325545613954059875691829017299378461963083556719058357516708594220132725886930574004788484982963078527525635094917220363501637005061718011261368486078733281718499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G033082P03AtanShifted.lo) = N3.frac (4534855164013325545613954059875691829017299378461963083556719058357516708594220132725886930574004788484982963078527525635094917220363501637005061718011261368486078733281718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G033082P03AtanPositive.lo = N3.frac (4534855164010643447882256985295383975798044505559681409973360472691133412018328091001078337088756059150086403756814046638816428873691528599085921163004048081916607512103030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dcfe67610478dfc7
  have hBridge46 : q11EdgeS000G033082P03AtanPositive.hi = N3.frac (4534855164013325545613954059875691829017299378461963083556719058357516708594220132725886930574004788484982963078527525635094917220363501637005061718011261368486078733281718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_406c38c094ef6058
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4534855164010643447882256985295383975798044505559681409973360472691133412018328091001078337088756059150086403756814046638816428873691528599085921163004048081916607512103030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4534855164010643447882256985295383975798044505559681409973360472691133412018328091001078337088756059150086403756814046638816428873691528599085921163004048081916607512103030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G033082P03AtanShifted.hi) = q11EdgeS000G033082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4534855164013325545613954059875691829017299378461963083556719058357516708594220132725886930574004788484982963078527525635094917220363501637005061718011261368486078733281718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4534855164013325545613954059875691829017299378461963083556719058357516708594220132725886930574004788484982963078527525635094917220363501637005061718011261368486078733281718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G033082P03AtanShifted.lo) = q11EdgeS000G033082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G033082P03AtanValue_exact : atanI q11EdgeS000G033082P03AtanArgument = q11EdgeS000G033082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G033082P03AtanArgument q11EdgeS000G033082P03AtanMagnitude q11EdgeS000G033082P03AtanPositive q11EdgeS000G033082P03AtanValue
    q11EdgeS000G033082P03AtanMagnitude_exact q11EdgeS000G033082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P03AtanArgument = N3.frac (556527498364467224559) (18391443706250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (18391443706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18391443706249999999 rfl
  have hInt7 : (0 : Int) * 18391443706250000000 ≤ (556527498364467224559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556527498364467224559 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G033082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G033082P03AtanPositive.lo = N3.frac (4534855164010643447882256985295383975798044505559681409973360472691133412018328091001078337088756059150086403756814046638816428873691528599085921163004048081916607512103030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dcfe67610478dfc7
  have hBridge10 : q11EdgeS000G033082P03AtanPositive.hi = N3.frac (4534855164013325545613954059875691829017299378461963083556719058357516708594220132725886930574004788484982963078527525635094917220363501637005061718011261368486078733281718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_406c38c094ef6058
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1690786722032 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4534855164010643447882256985295383975798044505559681409973360472691133412018328091001078337088756059150086403756814046638816428873691528599085921163004048081916607512103030557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1924306325395213317821756388295577802332457231523543634216542993008582809212115137173112184661126175046503894336734689624885243408089126511607473373172086720112748749737951232 rfl
  have hInt13 : (4534855164010643447882256985295383975798044505559681409973360472691133412018328091001078337088756059150086403756814046638816428873691528599085921163004048081916607512103030557 : Int) * 1099511627776 < ((1690786722032 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1024691273258420892873126209576406273899515587756653434628954200509224127968856169321225841515280880130729919393784178347318583014099024090136197132096751679887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G033082P03AtanPositive.lo) = N3.frac (1690786722032) 1099511627776 := root129_rdn_cert (1690786722032 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1690786722034 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4534855164013325545613954059875691829017299378461963083556719058357516708594220132725886930574004788484982963078527525635094917220363501637005061718011261368486078733281718499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1924306369574146889858433518722600856708200718335443916521285900386801788119551095677673593732476900268203833284363189914629484225958979412780951005517309625878453218101428223 rfl
  have hInt17 : (4534855164013325545613954059875691829017299378461963083556719058357516708594220132725886930574004788484982963078527525635094917220363501637005061718011261368486078733281718499 : Int) * 1099511627776 ≤ (1690786722034 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1024691229079487320836449079149383219523772100944753152324211293131005149061420210816664432443930154909029980446155678057574342196229171188962719499751528774121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G033082P03AtanPositive.hi) = N3.frac (1690786722034) 1099511627776 := root129_rup_cert (1690786722034 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G033082P03AtanValue.lo = N3.frac (105674170127) (68719476736) := rfl
  have hBridge20 : q11EdgeS000G033082P03AtanValue.hi = N3.frac (845393361017) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1690786722032 : Int) * 68719476736 = (105674170127 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G033082P03AtanPositive.lo) = q11EdgeS000G033082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1690786722034 : Int) * 549755813888 = (845393361017 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G033082P03AtanPositive.hi) = q11EdgeS000G033082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G033082P03 : EV := ⟨⟨((-728295736965 : Rat) / 1099511627776), ((-5689810445 : Rat) / 8589934592)⟩, ⟨((1268831134035 : Rat) / 2199023255552), ((158603891755 : Rat) / 274877906944)⟩, ⟨((105674170127 : Rat) / 68719476736), ((845393361017 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G033082P03AtU_exact : edge q11EdgeS000G033082P03U q11EdgeS000G033082Y = q11EdgeS000G033082P03 := by
  refine q11Edge082_exact q11EdgeS000G033082P03U q11EdgeS000G033082Y q11EdgeS000G033082P03LogArgument q11EdgeS000G033082P03AtanArgument q11EdgeS000G033082P03LogValue q11EdgeS000G033082P03AtanValue q11EdgeS000G033082P03
    q11EdgeS000G033082P03LogArgument_exact q11EdgeS000G033082P03AtanArgument_exact q11EdgeS000G033082P03LogValue_exact q11EdgeS000G033082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P03U = N3.frac (556527498364467224559) (312706400458633611250) := rfl
  have hBridge5 : q11EdgeS000G033082Y = N3.frac (14713154965000000) (250165120366906889) := rfl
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
  have hInt17 : 0 < (312706400458633611250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312706400458633611249 rfl
  have hInt18 : (0 : Int) * 312706400458633611250 ≤ (556527498364467224559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556527498364467224559 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G033082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250165120366906889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250165120366906888 rfl
  have hInt22 : (0 : Int) * 250165120366906889 ≤ (14713154965000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14713154965000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G033082P03LogValue.lo = N3.frac (1268831134035) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G033082P03LogValue.hi = N3.frac (158603891755) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1268831134035 : Int) * (2199023255552 : Int) = (1268831134035 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P03LogValue.lo) = N3.frac (1268831134035) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (158603891755 : Int) * (274877906944 : Int) = (158603891755 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P03LogValue.hi) = N3.frac (158603891755) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G033082P03AtanValue.lo = N3.frac (105674170127) (68719476736) := rfl
  have hBridge37 : q11EdgeS000G033082P03AtanValue.hi = N3.frac (845393361017) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1268831134035 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-930192121517 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P03LogValue.lo) - (1 : Rat)) = N3.frac (-930192121517) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312706400458633611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687648646768491909716545372160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (556527498364467224559 : Int) * (-930192121517 : Int) * (687648646768491909716545372160000 : Int) = (-517677494386192515301949054736003 : Int) * 312706400458633611250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P03LogValue.lo) - (1 : Rat))) = N3.frac (-517677494386192515301949054736003) (687648646768491909716545372160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (268612752643942152233025536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14713154965000000 : Int) * (105674170127 : Int) * (268612752643942152233025536 : Int) = (24293756888692573914921875 : Int) * 250165120366906889 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS000G033082Y * q11EdgeS000G033082P03AtanValue.lo) = N3.frac (24293756888692573914921875) (268612752643942152233025536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687648646768491909716545372160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (268612752643942152233025536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687648646768491909716545372160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-517677494386192515301949054736003 : Int) * 268612752643942152233025536 + (24293756888692573914921875 : Int) * 687648646768491909716545372160000) * (687648646768491909716545372160000 : Int) = (-455485476751139526079749054736003 : Int) * 687648646768491909716545372160000 * 268612752643942152233025536 := rfl
  have hBridge57 : ((q11EdgeS000G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P03AtanValue.lo)) = N3.frac (-455485476751139526079749054736003) (687648646768491909716545372160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((158603891755 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-116274015189 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P03LogValue.hi) - (1 : Rat)) = N3.frac (-116274015189) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312706400458633611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (85956080846061488714568171520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (556527498364467224559 : Int) * (-116274015189 : Int) * (85956080846061488714568171520000 : Int) = (-64709686797926234726265839826651 : Int) * 312706400458633611250 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P03LogValue.hi) - (1 : Rat))) = N3.frac (-64709686797926234726265839826651) (85956080846061488714568171520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148902021151537217864204288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14713154965000000 : Int) * (845393361017 : Int) * (2148902021151537217864204288 : Int) = (194350055109770484365703125 : Int) * 250165120366906889 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G033082Y * q11EdgeS000G033082P03AtanValue.hi) = N3.frac (194350055109770484365703125) (2148902021151537217864204288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (85956080846061488714568171520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148902021151537217864204288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (85956080846061488714568171520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-64709686797926234726265839826651 : Int) * 2148902021151537217864204288 + (194350055109770484365703125 : Int) * 85956080846061488714568171520000) * (85956080846061488714568171520000 : Int) = (-56935684593535415351637714826651 : Int) * 85956080846061488714568171520000 * 2148902021151537217864204288 := rfl
  have hBridge77 : ((q11EdgeS000G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P03AtanValue.hi)) = N3.frac (-56935684593535415351637714826651) (85956080846061488714568171520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687648646768491909716545372160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-728295736965 : Int) * 687648646768491909716545372160000 ≤ (-455485476751139526079749054736003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 270956745813568908747413412380672 rfl
  have hInt80 : (-455485476751139526079749054736003 : Int) * 1099511627776 < ((-728295736965 : Int)+1) * 687648646768491909716545372160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 416691900954923000969131959779327 rfl
  have hBridge81 : (rdn ((q11EdgeS000G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P03AtanValue.lo))) = N3.frac (-728295736965) 1099511627776 := root129_rdn_cert (-728295736965 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (85956080846061488714568171520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-728295736960 : Int)-1) * 85956080846061488714568171520000 < (-56935684593535415351637714826651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82598857713767797548720874061823 rfl
  have hInt84 : (-56935684593535415351637714826651 : Int) * 1099511627776 ≤ (-728295736960 : Int) * 85956080846061488714568171520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3357223132293691165847297458176 rfl
  have hBridge85 : (rup ((q11EdgeS000G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P03AtanValue.hi))) = N3.frac (-728295736960) 1099511627776 := root129_rup_cert (-728295736960 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G033082P03.g.lo = N3.frac (-728295736965) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-728295736965 : Int) * 1099511627776 = (-728295736965 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P03AtanValue.lo))) = q11EdgeS000G033082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G033082P03.g.hi = N3.frac (-5689810445) (8589934592) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-728295736960 : Int) * 8589934592 = (-5689810445 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P03AtanValue.hi))) = q11EdgeS000G033082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G033082P03.l.lo = N3.frac (1268831134035) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1268831134035 : Int) * 2199023255552 = (1268831134035 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P03LogValue.lo) = q11EdgeS000G033082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G033082P03.l.hi = N3.frac (158603891755) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (158603891755 : Int) * 274877906944 = (158603891755 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P03LogValue.hi) = q11EdgeS000G033082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G033082P03.a.lo = N3.frac (105674170127) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (105674170127 : Int) * 68719476736 = (105674170127 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS000G033082P03AtanValue.lo = q11EdgeS000G033082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G033082P03.a.hi = N3.frac (845393361017) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (845393361017 : Int) * 549755813888 = (845393361017 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G033082P03AtanValue.hi = q11EdgeS000G033082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G033082P03_exact : edge (q11EdgeS000G033082X - pinnedEdge 3) q11EdgeS000G033082Y = q11EdgeS000G033082P03 := by
  rw [q11EdgeS000G033082P03U_exact]
  exact q11EdgeS000G033082P03AtU_exact

end Li2Lean.P0.Q11Data
end
