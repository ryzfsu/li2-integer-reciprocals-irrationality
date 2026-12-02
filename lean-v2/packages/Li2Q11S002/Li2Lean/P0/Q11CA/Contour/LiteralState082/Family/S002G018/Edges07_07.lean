/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G018.Coordinates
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
def q11EdgeS002G018082P07U : Rat := ((12442323287856437587 : Rat) / 9821575899579330625)
def q11EdgeS002G018082P07LogArgument : Rat := ((157676761460510878403692276340926382569 : Rat) / 96463353151197537609440837723062890625)
def q11EdgeS002G018082P07AtanArgument : Rat := ((12442323287856437587 : Rat) / 1692735260156250000)
theorem q11EdgeS002G018082P07U_exact : q11EdgeS002G018082X - pinnedEdge 7 = q11EdgeS002G018082P07U := by
  have hBridge1 : q11EdgeS002G018082X = N3.frac (187932769399065476321) (78572607196634645000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9821575899579330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187932769399065476321 : Int) * 32 - (36 : Int) * 78572607196634645000) * (9821575899579330625 : Int) = (12442323287856437587 : Int) * 78572607196634645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G018082X - pinnedEdge 7) = N3.frac (12442323287856437587) (9821575899579330625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G018082P07U = N3.frac (12442323287856437587) (9821575899579330625) := rfl
  have hInt9 : (9821575899579330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9821575899579330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12442323287856437587 : Int) * 9821575899579330625 = (12442323287856437587 : Int) * 9821575899579330625 := rfl
  have hBridge12 : (q11EdgeS002G018082X - pinnedEdge 7) = q11EdgeS002G018082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G018082P07LogArgument_exact : q11EdgeS002G018082P07U ^ 2 + q11EdgeS002G018082Y ^ 2 = q11EdgeS002G018082P07LogArgument := by
  have hBridge1 : q11EdgeS002G018082P07U = N3.frac (12442323287856437587) (9821575899579330625) := rfl
  have hInt2 : (9821575899579330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9821575899579330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96463353151197537609440837723062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12442323287856437587 : Int) * (12442323287856437587 : Int) * (96463353151197537609440837723062890625 : Int) = (154811408799534631034917862278426382569 : Int) * 9821575899579330625 * 9821575899579330625 := rfl
  have hBridge6 : (q11EdgeS002G018082P07U * q11EdgeS002G018082P07U) = N3.frac (154811408799534631034917862278426382569) (96463353151197537609440837723062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P07U ^ 2) = (q11EdgeS002G018082P07U * q11EdgeS002G018082P07U) := pow_two q11EdgeS002G018082P07U
  have hBridge8 : (q11EdgeS002G018082P07U ^ 2) = N3.frac (154811408799534631034917862278426382569) (96463353151197537609440837723062890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
  have hInt10 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246946184067065696280168544571041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2708376416250000 : Int) * (2708376416250000 : Int) * (246946184067065696280168544571041 : Int) = (7335302812099193264062500000000 : Int) * 15714521439326929 * 15714521439326929 := rfl
  have hBridge14 : (q11EdgeS002G018082Y * q11EdgeS002G018082Y) = N3.frac (7335302812099193264062500000000) (246946184067065696280168544571041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G018082Y ^ 2) = (q11EdgeS002G018082Y * q11EdgeS002G018082Y) := pow_two q11EdgeS002G018082Y
  have hBridge16 : (q11EdgeS002G018082Y ^ 2) = N3.frac (7335302812099193264062500000000) (246946184067065696280168544571041) := hBridge15.trans hBridge14
  have hInt17 : (96463353151197537609440837723062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246946184067065696280168544571041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (96463353151197537609440837723062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((154811408799534631034917862278426382569 : Int) * 246946184067065696280168544571041 + (7335302812099193264062500000000 : Int) * 96463353151197537609440837723062890625) * (96463353151197537609440837723062890625 : Int) = (157676761460510878403692276340926382569 : Int) * 96463353151197537609440837723062890625 * 246946184067065696280168544571041 := rfl
  have hBridge21 : ((q11EdgeS002G018082P07U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = N3.frac (157676761460510878403692276340926382569) (96463353151197537609440837723062890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G018082P07LogArgument = N3.frac (157676761460510878403692276340926382569) (96463353151197537609440837723062890625) := rfl
  have hInt23 : (96463353151197537609440837723062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (96463353151197537609440837723062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157676761460510878403692276340926382569 : Int) * 96463353151197537609440837723062890625 = (157676761460510878403692276340926382569 : Int) * 96463353151197537609440837723062890625 := rfl
  have hBridge26 : ((q11EdgeS002G018082P07U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = q11EdgeS002G018082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G018082P07AtanArgument_exact : q11EdgeS002G018082P07U / q11EdgeS002G018082Y = q11EdgeS002G018082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G018082P07U = N3.frac (12442323287856437587) (9821575899579330625) := rfl
  have hBridge2 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
  have hInt3 : (9821575899579330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1692735260156250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2708376416250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12442323287856437587 : Int) * 15714521439326929 * (1692735260156250000 : Int) = (12442323287856437587 : Int) * 9821575899579330625 * (2708376416250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G018082P07U / q11EdgeS002G018082Y) = N3.frac (12442323287856437587) (1692735260156250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G018082P07AtanArgument = N3.frac (12442323287856437587) (1692735260156250000) := rfl
  have hInt10 : (1692735260156250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1692735260156250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12442323287856437587 : Int) * 1692735260156250000 = (12442323287856437587 : Int) * 1692735260156250000 := rfl
  have hBridge13 : (q11EdgeS002G018082P07U / q11EdgeS002G018082Y) = q11EdgeS002G018082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G018082P07LogK : Int := 1
def q11EdgeS002G018082P07LogDown : Rat := ((898618112435 : Rat) / 1099511627776)
def q11EdgeS002G018082P07LogUp : Rat := ((224654528109 : Rat) / 274877906944)
def q11EdgeS002G018082P07LogY : Rat := ((-200893515341 : Rat) / 1998129740211)
theorem q11EdgeS002G018082P07LogK_exact : logRed q11EdgeS002G018082P07LogArgument = q11EdgeS002G018082P07LogK := by
  have hBridge1 : q11EdgeS002G018082P07LogArgument = N3.frac (157676761460510878403692276340926382569) (96463353151197537609440837723062890625) := rfl
  have hInt2 : (96463353151197537609440837723062890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-35679302119322868579513117260419474846 : Int) * 157676761460510878403692276340926382569 + (58320560353402261200781506427904009039 : Int) * 96463353151197537609440837723062890625 = 1 := rfl
  have hBridge4 : q11EdgeS002G018082P07LogArgument.num = (157676761460510878403692276340926382569 : Int) ∧ q11EdgeS002G018082P07LogArgument.den = (96463353151197537609440837723062890625 : Nat) := N3.canonical hInt2 (-35679302119322868579513117260419474846) (58320560353402261200781506427904009039) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 157676761460510878403692276340926382569 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (157676761460510878403692276340926382569 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 157676761460510878403692276340926382569 = 126 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 96463353151197537609440837723062890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (96463353151197537609440837723062890625 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 96463353151197537609440837723062890625 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (96463353151197537609440837723062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (96463353151197537609440837723062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (157676761460510878403692276340926382569 : Int) * 1 * (96463353151197537609440837723062890625 : Int) = (157676761460510878403692276340926382569 : Int) * 96463353151197537609440837723062890625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G018082P07LogArgument / pow2z (0 : Int)) = N3.frac (157676761460510878403692276340926382569) (96463353151197537609440837723062890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (96463353151197537609440837723062890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96463353151197537609440837723062890624 rfl
  have hInt41 : (4 : Int) * 96463353151197537609440837723062890625 < (157676761460510878403692276340926382569 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87176871776742484773313478130527585206 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G018082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (126 : Int) - 126 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G018082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G018082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 157676761460510878403692276340926382569 : Int) - (Nat.log2 96463353151197537609440837723062890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G018082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G018082P07LogDown_exact : rdn (q11EdgeS002G018082P07LogArgument / pow2z q11EdgeS002G018082P07LogK) = q11EdgeS002G018082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G018082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G018082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G018082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P07LogArgument = N3.frac (157676761460510878403692276340926382569) (96463353151197537609440837723062890625) := rfl
  have hInt10 : (96463353151197537609440837723062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (192926706302395075218881675446125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (157676761460510878403692276340926382569 : Int) * 1 * (192926706302395075218881675446125781250 : Int) = (157676761460510878403692276340926382569 : Int) * 96463353151197537609440837723062890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P07LogArgument / pow2z q11EdgeS002G018082P07LogK) = N3.frac (157676761460510878403692276340926382569) (192926706302395075218881675446125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (192926706302395075218881675446125781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (898618112435 : Int) * 192926706302395075218881675446125781250 ≤ (157676761460510878403692276340926382569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134498245368003547202943945759787792794 rfl
  have hInt18 : (157676761460510878403692276340926382569 : Int) * 1099511627776 < ((898618112435 : Int)+1) * 192926706302395075218881675446125781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58428460934391528015937729686337988455 rfl
  have hBridge19 : (rdn (q11EdgeS002G018082P07LogArgument / pow2z q11EdgeS002G018082P07LogK)) = N3.frac (898618112435) 1099511627776 := root129_rdn_cert (898618112435 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G018082P07LogDown = N3.frac (898618112435) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (898618112435 : Int) * 1099511627776 = (898618112435 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G018082P07LogArgument / pow2z q11EdgeS002G018082P07LogK)) = q11EdgeS002G018082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G018082P07LogUp_exact : rup (q11EdgeS002G018082P07LogArgument / pow2z q11EdgeS002G018082P07LogK) = q11EdgeS002G018082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G018082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G018082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G018082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P07LogArgument = N3.frac (157676761460510878403692276340926382569) (96463353151197537609440837723062890625) := rfl
  have hInt10 : (96463353151197537609440837723062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (192926706302395075218881675446125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (157676761460510878403692276340926382569 : Int) * 1 * (192926706302395075218881675446125781250 : Int) = (157676761460510878403692276340926382569 : Int) * 96463353151197537609440837723062890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P07LogArgument / pow2z q11EdgeS002G018082P07LogK) = N3.frac (157676761460510878403692276340926382569) (192926706302395075218881675446125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (192926706302395075218881675446125781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((898618112436 : Int)-1) * 192926706302395075218881675446125781250 < (157676761460510878403692276340926382569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134498245368003547202943945759787792793 rfl
  have hInt18 : (157676761460510878403692276340926382569 : Int) * 1099511627776 ≤ (898618112436 : Int) * 192926706302395075218881675446125781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58428460934391528015937729686337988456 rfl
  have hBridge19 : (rup (q11EdgeS002G018082P07LogArgument / pow2z q11EdgeS002G018082P07LogK)) = N3.frac (898618112436) 1099511627776 := root129_rup_cert (898618112436 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G018082P07LogUp = N3.frac (224654528109) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (898618112436 : Int) * 274877906944 = (224654528109 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G018082P07LogArgument / pow2z q11EdgeS002G018082P07LogK)) = q11EdgeS002G018082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G018082P07LogY_exact : logCoordinate q11EdgeS002G018082P07LogDown = q11EdgeS002G018082P07LogY := by
  have hBridge1 : q11EdgeS002G018082P07LogDown = N3.frac (898618112435) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((898618112435 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-200893515341 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G018082P07LogDown - (1 : Rat)) = N3.frac (-200893515341) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((898618112435 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1998129740211 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G018082P07LogDown + (1 : Rat)) = N3.frac (1998129740211) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-200893515341 : Int) * 1099511627776 * (1998129740211 : Int) = (-200893515341 : Int) * 1099511627776 * (1998129740211 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G018082P07LogDown - (1 : Rat)) / (q11EdgeS002G018082P07LogDown + (1 : Rat))) = N3.frac (-200893515341) (1998129740211) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G018082P07LogDown = ((q11EdgeS002G018082P07LogDown - (1 : Rat)) / (q11EdgeS002G018082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G018082P07LogDown = N3.frac (-200893515341) (1998129740211) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G018082P07LogY = N3.frac (-200893515341) (1998129740211) := rfl
  have hInt23 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-200893515341 : Int) * 1998129740211 = (-200893515341 : Int) * 1998129740211 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G018082P07LogDown = q11EdgeS002G018082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G018082P07LogH0 : Rat := ((391892873677126519847008673711762612825622050554740862005768114821866695008972061066603582525607212109269263824389405519033452 : Rat) / 390568819041279526822928769259887397140407039072312934017041125036926998471672874805689622771393475697441323819990722772541385)
def q11EdgeS002G018082P07LogH1 : Rat := ((32807570407351203040058515065705878831056491197214873684539292110974077227058950026737912869748240107 : Rat) / 97825077524277319098297630816216754024292387301517345935192945778083133198330558249455655189751905185)
def q11EdgeS002G018082P07LogH2 : Rat := ((4936077683093194239129060498353501250270179666260555295164473197426224077152 : Rat) / 24502073197039914001432886362878106657029925456394912264634086519420228012985)
def q11EdgeS002G018082P07LogH3 : Rat := ((176732558455876675084018950482513694407182938184231 : Rat) / 1227398139917879586369195472397751713196443068716957)
def q11EdgeS002G018082P07LogH4 : Rat := ((4920107876269671474965140 : Rat) / 43917747045872461853569731)
def q11EdgeS002G018082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082P07LogP1 : Rat := ((40358204506064602346281 : Rat) / 3992522458715678350324521)
def q11EdgeS002G018082P07LogP2 : Rat := ((1628784670953333173441556226547517010234530961 : Rat) / 15940235583349085537262278862308463807746013879441)
def q11EdgeS002G018082P07LogP3 : Rat := ((65734824846677761507438405901964193873421849926022619256166137706041 : Rat) / 63641748563740036367358146397085991316960845341285486401646977972520072761)
def q11EdgeS002G018082P07LogP4 : Rat := ((2652939504332557817516959985071433791888348622313935656153439114534785853093297991667583521 : Rat) / 254091110452668361294279560561601958504655551432512586844657002020995151164494956492092610882472481)
def q11EdgeS002G018082P07LogP5 : Rat := ((107067875058071027549939936600841316248215022974313906131353767254365221932201219301621132943211576709266131235401 : Rat) / 1014464465042284485254360439636071161403654646941072555888418506589420775251098376118674344860762274538808633298677202006601)
def q11EdgeS002G018082P07LogP6 : Rat := ((4321067197623403991674108436859103043604721291447048027351195635017489193097333655993487659727440246674333920564567989988360565727893681 : Rat) / 4050272160250306981807313760971194671973482294695381873054465793369553378216627105885470535958584219529044702461996358444518230346678917060734163121)
theorem q11EdgeS002G018082P07LogH6_exact : hsum (q11EdgeS002G018082P07LogY ^ 2) 6 0 = q11EdgeS002G018082P07LogH6 := by
  have hBridge1 : q11EdgeS002G018082P07LogY = N3.frac (-200893515341) (1998129740211) := rfl
  have hInt2 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200893515341 : Int) * (-200893515341 : Int) * (3992522458715678350324521 : Int) = (40358204506064602346281 : Int) * 1998129740211 * 1998129740211 := rfl
  have hBridge6 : (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogY) = N3.frac (40358204506064602346281) (3992522458715678350324521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P07LogY ^ 2) = (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogY) := pow_two q11EdgeS002G018082P07LogY
  have hBridge8 : (q11EdgeS002G018082P07LogY ^ 2) = N3.frac (40358204506064602346281) (3992522458715678350324521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G018082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G018082P07LogH5_exact : hsum (q11EdgeS002G018082P07LogY ^ 2) 5 1 = q11EdgeS002G018082P07LogH5 := by
  have hBridge1 : q11EdgeS002G018082P07LogY = N3.frac (-200893515341) (1998129740211) := rfl
  have hInt2 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200893515341 : Int) * (-200893515341 : Int) * (3992522458715678350324521 : Int) = (40358204506064602346281 : Int) * 1998129740211 * 1998129740211 := rfl
  have hBridge6 : (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogY) = N3.frac (40358204506064602346281) (3992522458715678350324521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P07LogY ^ 2) = (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogY) := pow_two q11EdgeS002G018082P07LogY
  have hBridge8 : (q11EdgeS002G018082P07LogY ^ 2) = N3.frac (40358204506064602346281) (3992522458715678350324521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40358204506064602346281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3992522458715678350324521 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G018082P07LogY ^ 2) * q11EdgeS002G018082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082P07LogY ^ 2) * q11EdgeS002G018082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082P07LogY ^ 2) * q11EdgeS002G018082P07LogH6)) = q11EdgeS002G018082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P07LogY ^ 2) 5 0 q11EdgeS002G018082P07LogH6 q11EdgeS002G018082P07LogH5 q11EdgeS002G018082P07LogH6_exact hBridge32
theorem q11EdgeS002G018082P07LogH4_exact : hsum (q11EdgeS002G018082P07LogY ^ 2) 4 2 = q11EdgeS002G018082P07LogH4 := by
  have hBridge1 : q11EdgeS002G018082P07LogY = N3.frac (-200893515341) (1998129740211) := rfl
  have hInt2 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200893515341 : Int) * (-200893515341 : Int) * (3992522458715678350324521 : Int) = (40358204506064602346281 : Int) * 1998129740211 * 1998129740211 := rfl
  have hBridge6 : (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogY) = N3.frac (40358204506064602346281) (3992522458715678350324521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P07LogY ^ 2) = (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogY) := pow_two q11EdgeS002G018082P07LogY
  have hBridge8 : (q11EdgeS002G018082P07LogY ^ 2) = N3.frac (40358204506064602346281) (3992522458715678350324521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P07LogH4 = N3.frac (4920107876269671474965140) (43917747045872461853569731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43917747045872461853569731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40358204506064602346281 : Int) * (1 : Int) * (43917747045872461853569731 : Int) = (40358204506064602346281 : Int) * 3992522458715678350324521 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G018082P07LogY ^ 2) * q11EdgeS002G018082P07LogH5) = N3.frac (40358204506064602346281) (43917747045872461853569731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43917747045872461853569731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43917747045872461853569731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43917747045872461853569731 + (40358204506064602346281 : Int) * 9) * (43917747045872461853569731 : Int) = (4920107876269671474965140 : Int) * 9 * 43917747045872461853569731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082P07LogY ^ 2) * q11EdgeS002G018082P07LogH5)) = N3.frac (4920107876269671474965140) (43917747045872461853569731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43917747045872461853569731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43917747045872461853569731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4920107876269671474965140 : Int) * 43917747045872461853569731 = (4920107876269671474965140 : Int) * 43917747045872461853569731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082P07LogY ^ 2) * q11EdgeS002G018082P07LogH5)) = q11EdgeS002G018082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P07LogY ^ 2) 4 1 q11EdgeS002G018082P07LogH5 q11EdgeS002G018082P07LogH4 q11EdgeS002G018082P07LogH5_exact hBridge32
theorem q11EdgeS002G018082P07LogH3_exact : hsum (q11EdgeS002G018082P07LogY ^ 2) 3 3 = q11EdgeS002G018082P07LogH3 := by
  have hBridge1 : q11EdgeS002G018082P07LogY = N3.frac (-200893515341) (1998129740211) := rfl
  have hInt2 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200893515341 : Int) * (-200893515341 : Int) * (3992522458715678350324521 : Int) = (40358204506064602346281 : Int) * 1998129740211 * 1998129740211 := rfl
  have hBridge6 : (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogY) = N3.frac (40358204506064602346281) (3992522458715678350324521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P07LogY ^ 2) = (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogY) := pow_two q11EdgeS002G018082P07LogY
  have hBridge8 : (q11EdgeS002G018082P07LogY ^ 2) = N3.frac (40358204506064602346281) (3992522458715678350324521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P07LogH3 = N3.frac (176732558455876675084018950482513694407182938184231) (1227398139917879586369195472397751713196443068716957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P07LogH4 = N3.frac (4920107876269671474965140) (43917747045872461853569731) := rfl
  have hInt19 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43917747045872461853569731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175342591416839940909885067485393101885206152673851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40358204506064602346281 : Int) * (4920107876269671474965140 : Int) * (175342591416839940909885067485393101885206152673851 : Int) = (198566719862390596304840428160084645996683644340 : Int) * 3992522458715678350324521 * 43917747045872461853569731 := rfl
  have hBridge23 : ((q11EdgeS002G018082P07LogY ^ 2) * q11EdgeS002G018082P07LogH4) = N3.frac (198566719862390596304840428160084645996683644340) (175342591416839940909885067485393101885206152673851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175342591416839940909885067485393101885206152673851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1227398139917879586369195472397751713196443068716957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 175342591416839940909885067485393101885206152673851 + (198566719862390596304840428160084645996683644340 : Int) * 7) * (1227398139917879586369195472397751713196443068716957 : Int) = (176732558455876675084018950482513694407182938184231 : Int) * 7 * 175342591416839940909885067485393101885206152673851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082P07LogY ^ 2) * q11EdgeS002G018082P07LogH4)) = N3.frac (176732558455876675084018950482513694407182938184231) (1227398139917879586369195472397751713196443068716957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1227398139917879586369195472397751713196443068716957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1227398139917879586369195472397751713196443068716957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (176732558455876675084018950482513694407182938184231 : Int) * 1227398139917879586369195472397751713196443068716957 = (176732558455876675084018950482513694407182938184231 : Int) * 1227398139917879586369195472397751713196443068716957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082P07LogY ^ 2) * q11EdgeS002G018082P07LogH4)) = q11EdgeS002G018082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P07LogY ^ 2) 3 2 q11EdgeS002G018082P07LogH4 q11EdgeS002G018082P07LogH3 q11EdgeS002G018082P07LogH4_exact hBridge32
theorem q11EdgeS002G018082P07LogH2_exact : hsum (q11EdgeS002G018082P07LogY ^ 2) 2 4 = q11EdgeS002G018082P07LogH2 := by
  have hBridge1 : q11EdgeS002G018082P07LogY = N3.frac (-200893515341) (1998129740211) := rfl
  have hInt2 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200893515341 : Int) * (-200893515341 : Int) * (3992522458715678350324521 : Int) = (40358204506064602346281 : Int) * 1998129740211 * 1998129740211 := rfl
  have hBridge6 : (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogY) = N3.frac (40358204506064602346281) (3992522458715678350324521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P07LogY ^ 2) = (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogY) := pow_two q11EdgeS002G018082P07LogY
  have hBridge8 : (q11EdgeS002G018082P07LogY ^ 2) = N3.frac (40358204506064602346281) (3992522458715678350324521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P07LogH2 = N3.frac (4936077683093194239129060498353501250270179666260555295164473197426224077152) (24502073197039914001432886362878106657029925456394912264634086519420228012985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P07LogH3 = N3.frac (176732558455876675084018950482513694407182938184231) (1227398139917879586369195472397751713196443068716957) := rfl
  have hInt19 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1227398139917879586369195472397751713196443068716957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4900414639407982800286577272575621331405985091278982452926817303884045602597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40358204506064602346281 : Int) * (176732558455876675084018950482513694407182938184231 : Int) * (4900414639407982800286577272575621331405985091278982452926817303884045602597 : Int) = (7132608737042287768496645155575983772838914996314568447531178708435694911 : Int) * 3992522458715678350324521 * 1227398139917879586369195472397751713196443068716957 := rfl
  have hBridge23 : ((q11EdgeS002G018082P07LogY ^ 2) * q11EdgeS002G018082P07LogH3) = N3.frac (7132608737042287768496645155575983772838914996314568447531178708435694911) (4900414639407982800286577272575621331405985091278982452926817303884045602597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4900414639407982800286577272575621331405985091278982452926817303884045602597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24502073197039914001432886362878106657029925456394912264634086519420228012985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4900414639407982800286577272575621331405985091278982452926817303884045602597 + (7132608737042287768496645155575983772838914996314568447531178708435694911 : Int) * 5) * (24502073197039914001432886362878106657029925456394912264634086519420228012985 : Int) = (4936077683093194239129060498353501250270179666260555295164473197426224077152 : Int) * 5 * 4900414639407982800286577272575621331405985091278982452926817303884045602597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082P07LogY ^ 2) * q11EdgeS002G018082P07LogH3)) = N3.frac (4936077683093194239129060498353501250270179666260555295164473197426224077152) (24502073197039914001432886362878106657029925456394912264634086519420228012985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24502073197039914001432886362878106657029925456394912264634086519420228012985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24502073197039914001432886362878106657029925456394912264634086519420228012985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4936077683093194239129060498353501250270179666260555295164473197426224077152 : Int) * 24502073197039914001432886362878106657029925456394912264634086519420228012985 = (4936077683093194239129060498353501250270179666260555295164473197426224077152 : Int) * 24502073197039914001432886362878106657029925456394912264634086519420228012985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082P07LogY ^ 2) * q11EdgeS002G018082P07LogH3)) = q11EdgeS002G018082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P07LogY ^ 2) 2 3 q11EdgeS002G018082P07LogH3 q11EdgeS002G018082P07LogH2 q11EdgeS002G018082P07LogH3_exact hBridge32
theorem q11EdgeS002G018082P07LogH1_exact : hsum (q11EdgeS002G018082P07LogY ^ 2) 1 5 = q11EdgeS002G018082P07LogH1 := by
  have hBridge1 : q11EdgeS002G018082P07LogY = N3.frac (-200893515341) (1998129740211) := rfl
  have hInt2 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200893515341 : Int) * (-200893515341 : Int) * (3992522458715678350324521 : Int) = (40358204506064602346281 : Int) * 1998129740211 * 1998129740211 := rfl
  have hBridge6 : (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogY) = N3.frac (40358204506064602346281) (3992522458715678350324521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P07LogY ^ 2) = (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogY) := pow_two q11EdgeS002G018082P07LogY
  have hBridge8 : (q11EdgeS002G018082P07LogY ^ 2) = N3.frac (40358204506064602346281) (3992522458715678350324521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P07LogH1 = N3.frac (32807570407351203040058515065705878831056491197214873684539292110974077227058950026737912869748240107) (97825077524277319098297630816216754024292387301517345935192945778083133198330558249455655189751905185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P07LogH2 = N3.frac (4936077683093194239129060498353501250270179666260555295164473197426224077152) (24502073197039914001432886362878106657029925456394912264634086519420228012985) := rfl
  have hInt19 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24502073197039914001432886362878106657029925456394912264634086519420228012985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (97825077524277319098297630816216754024292387301517345935192945778083133198330558249455655189751905185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40358204506064602346281 : Int) * (4936077683093194239129060498353501250270179666260555295164473197426224077152 : Int) * (97825077524277319098297630816216754024292387301517345935192945778083133198330558249455655189751905185 : Int) = (199211232592096673959304793633627489625695430042425039474976851613032827615430610252694473164271712 : Int) * 3992522458715678350324521 * 24502073197039914001432886362878106657029925456394912264634086519420228012985 := rfl
  have hBridge23 : ((q11EdgeS002G018082P07LogY ^ 2) * q11EdgeS002G018082P07LogH2) = N3.frac (199211232592096673959304793633627489625695430042425039474976851613032827615430610252694473164271712) (97825077524277319098297630816216754024292387301517345935192945778083133198330558249455655189751905185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97825077524277319098297630816216754024292387301517345935192945778083133198330558249455655189751905185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (97825077524277319098297630816216754024292387301517345935192945778083133198330558249455655189751905185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 97825077524277319098297630816216754024292387301517345935192945778083133198330558249455655189751905185 + (199211232592096673959304793633627489625695430042425039474976851613032827615430610252694473164271712 : Int) * 3) * (97825077524277319098297630816216754024292387301517345935192945778083133198330558249455655189751905185 : Int) = (32807570407351203040058515065705878831056491197214873684539292110974077227058950026737912869748240107 : Int) * 3 * 97825077524277319098297630816216754024292387301517345935192945778083133198330558249455655189751905185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082P07LogY ^ 2) * q11EdgeS002G018082P07LogH2)) = N3.frac (32807570407351203040058515065705878831056491197214873684539292110974077227058950026737912869748240107) (97825077524277319098297630816216754024292387301517345935192945778083133198330558249455655189751905185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (97825077524277319098297630816216754024292387301517345935192945778083133198330558249455655189751905185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (97825077524277319098297630816216754024292387301517345935192945778083133198330558249455655189751905185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32807570407351203040058515065705878831056491197214873684539292110974077227058950026737912869748240107 : Int) * 97825077524277319098297630816216754024292387301517345935192945778083133198330558249455655189751905185 = (32807570407351203040058515065705878831056491197214873684539292110974077227058950026737912869748240107 : Int) * 97825077524277319098297630816216754024292387301517345935192945778083133198330558249455655189751905185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082P07LogY ^ 2) * q11EdgeS002G018082P07LogH2)) = q11EdgeS002G018082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P07LogY ^ 2) 1 4 q11EdgeS002G018082P07LogH2 q11EdgeS002G018082P07LogH1 q11EdgeS002G018082P07LogH2_exact hBridge32
theorem q11EdgeS002G018082P07LogH0_exact : hsum (q11EdgeS002G018082P07LogY ^ 2) 0 6 = q11EdgeS002G018082P07LogH0 := by
  have hBridge1 : q11EdgeS002G018082P07LogY = N3.frac (-200893515341) (1998129740211) := rfl
  have hInt2 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200893515341 : Int) * (-200893515341 : Int) * (3992522458715678350324521 : Int) = (40358204506064602346281 : Int) * 1998129740211 * 1998129740211 := rfl
  have hBridge6 : (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogY) = N3.frac (40358204506064602346281) (3992522458715678350324521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P07LogY ^ 2) = (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogY) := pow_two q11EdgeS002G018082P07LogY
  have hBridge8 : (q11EdgeS002G018082P07LogY ^ 2) = N3.frac (40358204506064602346281) (3992522458715678350324521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P07LogH0 = N3.frac (391892873677126519847008673711762612825622050554740862005768114821866695008972061066603582525607212109269263824389405519033452) (390568819041279526822928769259887397140407039072312934017041125036926998471672874805689622771393475697441323819990722772541385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P07LogH1 = N3.frac (32807570407351203040058515065705878831056491197214873684539292110974077227058950026737912869748240107) (97825077524277319098297630816216754024292387301517345935192945778083133198330558249455655189751905185) := rfl
  have hInt19 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (97825077524277319098297630816216754024292387301517345935192945778083133198330558249455655189751905185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (390568819041279526822928769259887397140407039072312934017041125036926998471672874805689622771393475697441323819990722772541385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40358204506064602346281 : Int) * (32807570407351203040058515065705878831056491197214873684539292110974077227058950026737912869748240107 : Int) * (390568819041279526822928769259887397140407039072312934017041125036926998471672874805689622771393475697441323819990722772541385 : Int) = (1324054635846993024079904451875215685215011482427927988726989784939696537299186260913959754213736411827940004398682746492067 : Int) * 3992522458715678350324521 * 97825077524277319098297630816216754024292387301517345935192945778083133198330558249455655189751905185 := rfl
  have hBridge23 : ((q11EdgeS002G018082P07LogY ^ 2) * q11EdgeS002G018082P07LogH1) = N3.frac (1324054635846993024079904451875215685215011482427927988726989784939696537299186260913959754213736411827940004398682746492067) (390568819041279526822928769259887397140407039072312934017041125036926998471672874805689622771393475697441323819990722772541385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (390568819041279526822928769259887397140407039072312934017041125036926998471672874805689622771393475697441323819990722772541385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (390568819041279526822928769259887397140407039072312934017041125036926998471672874805689622771393475697441323819990722772541385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 390568819041279526822928769259887397140407039072312934017041125036926998471672874805689622771393475697441323819990722772541385 + (1324054635846993024079904451875215685215011482427927988726989784939696537299186260913959754213736411827940004398682746492067 : Int) * 1) * (390568819041279526822928769259887397140407039072312934017041125036926998471672874805689622771393475697441323819990722772541385 : Int) = (391892873677126519847008673711762612825622050554740862005768114821866695008972061066603582525607212109269263824389405519033452 : Int) * 1 * 390568819041279526822928769259887397140407039072312934017041125036926998471672874805689622771393475697441323819990722772541385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082P07LogY ^ 2) * q11EdgeS002G018082P07LogH1)) = N3.frac (391892873677126519847008673711762612825622050554740862005768114821866695008972061066603582525607212109269263824389405519033452) (390568819041279526822928769259887397140407039072312934017041125036926998471672874805689622771393475697441323819990722772541385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (390568819041279526822928769259887397140407039072312934017041125036926998471672874805689622771393475697441323819990722772541385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (390568819041279526822928769259887397140407039072312934017041125036926998471672874805689622771393475697441323819990722772541385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (391892873677126519847008673711762612825622050554740862005768114821866695008972061066603582525607212109269263824389405519033452 : Int) * 390568819041279526822928769259887397140407039072312934017041125036926998471672874805689622771393475697441323819990722772541385 = (391892873677126519847008673711762612825622050554740862005768114821866695008972061066603582525607212109269263824389405519033452 : Int) * 390568819041279526822928769259887397140407039072312934017041125036926998471672874805689622771393475697441323819990722772541385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082P07LogY ^ 2) * q11EdgeS002G018082P07LogH1)) = q11EdgeS002G018082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P07LogY ^ 2) 0 5 q11EdgeS002G018082P07LogH1 q11EdgeS002G018082P07LogH0 q11EdgeS002G018082P07LogH1_exact hBridge32
theorem q11EdgeS002G018082P07LogP0_exact : (q11EdgeS002G018082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G018082P07LogP0 := by
  have hBridge1 : q11EdgeS002G018082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G018082P07LogP1_exact : (q11EdgeS002G018082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G018082P07LogP1 := by
  have hBridge1 : q11EdgeS002G018082P07LogP1 = N3.frac (40358204506064602346281) (3992522458715678350324521) := rfl
  have hBridge2 : q11EdgeS002G018082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082P07LogY = N3.frac (-200893515341) (1998129740211) := rfl
  have hInt4 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200893515341 : Int) * (-200893515341 : Int) * (3992522458715678350324521 : Int) = (40358204506064602346281 : Int) * 1998129740211 * 1998129740211 := rfl
  have hBridge8 : (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogY) = N3.frac (40358204506064602346281) (3992522458715678350324521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P07LogY ^ 2) = (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogY) := pow_two q11EdgeS002G018082P07LogY
  have hBridge10 : (q11EdgeS002G018082P07LogY ^ 2) = N3.frac (40358204506064602346281) (3992522458715678350324521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (40358204506064602346281 : Int) * (3992522458715678350324521 : Int) = (40358204506064602346281 : Int) * 1 * 3992522458715678350324521 := rfl
  have hBridge15 : (q11EdgeS002G018082P07LogP0 * (q11EdgeS002G018082P07LogY ^ 2)) = N3.frac (40358204506064602346281) (3992522458715678350324521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40358204506064602346281 : Int) * 3992522458715678350324521 = (40358204506064602346281 : Int) * 3992522458715678350324521 := rfl
  have hBridge19 : (q11EdgeS002G018082P07LogP0 * (q11EdgeS002G018082P07LogY ^ 2)) = q11EdgeS002G018082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P07LogY ^ 2) 0 q11EdgeS002G018082P07LogP0 q11EdgeS002G018082P07LogP1 q11EdgeS002G018082P07LogP0_exact hBridge19
theorem q11EdgeS002G018082P07LogP2_exact : (q11EdgeS002G018082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G018082P07LogP2 := by
  have hBridge1 : q11EdgeS002G018082P07LogP2 = N3.frac (1628784670953333173441556226547517010234530961) (15940235583349085537262278862308463807746013879441) := rfl
  have hBridge2 : q11EdgeS002G018082P07LogP1 = N3.frac (40358204506064602346281) (3992522458715678350324521) := rfl
  have hBridge3 : q11EdgeS002G018082P07LogY = N3.frac (-200893515341) (1998129740211) := rfl
  have hInt4 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200893515341 : Int) * (-200893515341 : Int) * (3992522458715678350324521 : Int) = (40358204506064602346281 : Int) * 1998129740211 * 1998129740211 := rfl
  have hBridge8 : (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogY) = N3.frac (40358204506064602346281) (3992522458715678350324521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P07LogY ^ 2) = (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogY) := pow_two q11EdgeS002G018082P07LogY
  have hBridge10 : (q11EdgeS002G018082P07LogY ^ 2) = N3.frac (40358204506064602346281) (3992522458715678350324521) := hBridge9.trans hBridge8
  have hInt11 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15940235583349085537262278862308463807746013879441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40358204506064602346281 : Int) * (40358204506064602346281 : Int) * (15940235583349085537262278862308463807746013879441 : Int) = (1628784670953333173441556226547517010234530961 : Int) * 3992522458715678350324521 * 3992522458715678350324521 := rfl
  have hBridge15 : (q11EdgeS002G018082P07LogP1 * (q11EdgeS002G018082P07LogY ^ 2)) = N3.frac (1628784670953333173441556226547517010234530961) (15940235583349085537262278862308463807746013879441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15940235583349085537262278862308463807746013879441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15940235583349085537262278862308463807746013879441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1628784670953333173441556226547517010234530961 : Int) * 15940235583349085537262278862308463807746013879441 = (1628784670953333173441556226547517010234530961 : Int) * 15940235583349085537262278862308463807746013879441 := rfl
  have hBridge19 : (q11EdgeS002G018082P07LogP1 * (q11EdgeS002G018082P07LogY ^ 2)) = q11EdgeS002G018082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P07LogY ^ 2) 1 q11EdgeS002G018082P07LogP1 q11EdgeS002G018082P07LogP2 q11EdgeS002G018082P07LogP1_exact hBridge19
theorem q11EdgeS002G018082P07LogP3_exact : (q11EdgeS002G018082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G018082P07LogP3 := by
  have hBridge1 : q11EdgeS002G018082P07LogP3 = N3.frac (65734824846677761507438405901964193873421849926022619256166137706041) (63641748563740036367358146397085991316960845341285486401646977972520072761) := rfl
  have hBridge2 : q11EdgeS002G018082P07LogP2 = N3.frac (1628784670953333173441556226547517010234530961) (15940235583349085537262278862308463807746013879441) := rfl
  have hBridge3 : q11EdgeS002G018082P07LogY = N3.frac (-200893515341) (1998129740211) := rfl
  have hInt4 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200893515341 : Int) * (-200893515341 : Int) * (3992522458715678350324521 : Int) = (40358204506064602346281 : Int) * 1998129740211 * 1998129740211 := rfl
  have hBridge8 : (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogY) = N3.frac (40358204506064602346281) (3992522458715678350324521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P07LogY ^ 2) = (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogY) := pow_two q11EdgeS002G018082P07LogY
  have hBridge10 : (q11EdgeS002G018082P07LogY ^ 2) = N3.frac (40358204506064602346281) (3992522458715678350324521) := hBridge9.trans hBridge8
  have hInt11 : (15940235583349085537262278862308463807746013879441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63641748563740036367358146397085991316960845341285486401646977972520072761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1628784670953333173441556226547517010234530961 : Int) * (40358204506064602346281 : Int) * (63641748563740036367358146397085991316960845341285486401646977972520072761 : Int) = (65734824846677761507438405901964193873421849926022619256166137706041 : Int) * 15940235583349085537262278862308463807746013879441 * 3992522458715678350324521 := rfl
  have hBridge15 : (q11EdgeS002G018082P07LogP2 * (q11EdgeS002G018082P07LogY ^ 2)) = N3.frac (65734824846677761507438405901964193873421849926022619256166137706041) (63641748563740036367358146397085991316960845341285486401646977972520072761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63641748563740036367358146397085991316960845341285486401646977972520072761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63641748563740036367358146397085991316960845341285486401646977972520072761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65734824846677761507438405901964193873421849926022619256166137706041 : Int) * 63641748563740036367358146397085991316960845341285486401646977972520072761 = (65734824846677761507438405901964193873421849926022619256166137706041 : Int) * 63641748563740036367358146397085991316960845341285486401646977972520072761 := rfl
  have hBridge19 : (q11EdgeS002G018082P07LogP2 * (q11EdgeS002G018082P07LogY ^ 2)) = q11EdgeS002G018082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P07LogY ^ 2) 2 q11EdgeS002G018082P07LogP2 q11EdgeS002G018082P07LogP3 q11EdgeS002G018082P07LogP2_exact hBridge19
theorem q11EdgeS002G018082P07LogP4_exact : (q11EdgeS002G018082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G018082P07LogP4 := by
  have hBridge1 : q11EdgeS002G018082P07LogP4 = N3.frac (2652939504332557817516959985071433791888348622313935656153439114534785853093297991667583521) (254091110452668361294279560561601958504655551432512586844657002020995151164494956492092610882472481) := rfl
  have hBridge2 : q11EdgeS002G018082P07LogP3 = N3.frac (65734824846677761507438405901964193873421849926022619256166137706041) (63641748563740036367358146397085991316960845341285486401646977972520072761) := rfl
  have hBridge3 : q11EdgeS002G018082P07LogY = N3.frac (-200893515341) (1998129740211) := rfl
  have hInt4 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200893515341 : Int) * (-200893515341 : Int) * (3992522458715678350324521 : Int) = (40358204506064602346281 : Int) * 1998129740211 * 1998129740211 := rfl
  have hBridge8 : (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogY) = N3.frac (40358204506064602346281) (3992522458715678350324521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P07LogY ^ 2) = (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogY) := pow_two q11EdgeS002G018082P07LogY
  have hBridge10 : (q11EdgeS002G018082P07LogY ^ 2) = N3.frac (40358204506064602346281) (3992522458715678350324521) := hBridge9.trans hBridge8
  have hInt11 : (63641748563740036367358146397085991316960845341285486401646977972520072761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (254091110452668361294279560561601958504655551432512586844657002020995151164494956492092610882472481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65734824846677761507438405901964193873421849926022619256166137706041 : Int) * (40358204506064602346281 : Int) * (254091110452668361294279560561601958504655551432512586844657002020995151164494956492092610882472481 : Int) = (2652939504332557817516959985071433791888348622313935656153439114534785853093297991667583521 : Int) * 63641748563740036367358146397085991316960845341285486401646977972520072761 * 3992522458715678350324521 := rfl
  have hBridge15 : (q11EdgeS002G018082P07LogP3 * (q11EdgeS002G018082P07LogY ^ 2)) = N3.frac (2652939504332557817516959985071433791888348622313935656153439114534785853093297991667583521) (254091110452668361294279560561601958504655551432512586844657002020995151164494956492092610882472481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (254091110452668361294279560561601958504655551432512586844657002020995151164494956492092610882472481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (254091110452668361294279560561601958504655551432512586844657002020995151164494956492092610882472481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2652939504332557817516959985071433791888348622313935656153439114534785853093297991667583521 : Int) * 254091110452668361294279560561601958504655551432512586844657002020995151164494956492092610882472481 = (2652939504332557817516959985071433791888348622313935656153439114534785853093297991667583521 : Int) * 254091110452668361294279560561601958504655551432512586844657002020995151164494956492092610882472481 := rfl
  have hBridge19 : (q11EdgeS002G018082P07LogP3 * (q11EdgeS002G018082P07LogY ^ 2)) = q11EdgeS002G018082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P07LogY ^ 2) 3 q11EdgeS002G018082P07LogP3 q11EdgeS002G018082P07LogP4 q11EdgeS002G018082P07LogP3_exact hBridge19
theorem q11EdgeS002G018082P07LogP5_exact : (q11EdgeS002G018082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G018082P07LogP5 := by
  have hBridge1 : q11EdgeS002G018082P07LogP5 = N3.frac (107067875058071027549939936600841316248215022974313906131353767254365221932201219301621132943211576709266131235401) (1014464465042284485254360439636071161403654646941072555888418506589420775251098376118674344860762274538808633298677202006601) := rfl
  have hBridge2 : q11EdgeS002G018082P07LogP4 = N3.frac (2652939504332557817516959985071433791888348622313935656153439114534785853093297991667583521) (254091110452668361294279560561601958504655551432512586844657002020995151164494956492092610882472481) := rfl
  have hBridge3 : q11EdgeS002G018082P07LogY = N3.frac (-200893515341) (1998129740211) := rfl
  have hInt4 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200893515341 : Int) * (-200893515341 : Int) * (3992522458715678350324521 : Int) = (40358204506064602346281 : Int) * 1998129740211 * 1998129740211 := rfl
  have hBridge8 : (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogY) = N3.frac (40358204506064602346281) (3992522458715678350324521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P07LogY ^ 2) = (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogY) := pow_two q11EdgeS002G018082P07LogY
  have hBridge10 : (q11EdgeS002G018082P07LogY ^ 2) = N3.frac (40358204506064602346281) (3992522458715678350324521) := hBridge9.trans hBridge8
  have hInt11 : (254091110452668361294279560561601958504655551432512586844657002020995151164494956492092610882472481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1014464465042284485254360439636071161403654646941072555888418506589420775251098376118674344860762274538808633298677202006601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2652939504332557817516959985071433791888348622313935656153439114534785853093297991667583521 : Int) * (40358204506064602346281 : Int) * (1014464465042284485254360439636071161403654646941072555888418506589420775251098376118674344860762274538808633298677202006601 : Int) = (107067875058071027549939936600841316248215022974313906131353767254365221932201219301621132943211576709266131235401 : Int) * 254091110452668361294279560561601958504655551432512586844657002020995151164494956492092610882472481 * 3992522458715678350324521 := rfl
  have hBridge15 : (q11EdgeS002G018082P07LogP4 * (q11EdgeS002G018082P07LogY ^ 2)) = N3.frac (107067875058071027549939936600841316248215022974313906131353767254365221932201219301621132943211576709266131235401) (1014464465042284485254360439636071161403654646941072555888418506589420775251098376118674344860762274538808633298677202006601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1014464465042284485254360439636071161403654646941072555888418506589420775251098376118674344860762274538808633298677202006601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1014464465042284485254360439636071161403654646941072555888418506589420775251098376118674344860762274538808633298677202006601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (107067875058071027549939936600841316248215022974313906131353767254365221932201219301621132943211576709266131235401 : Int) * 1014464465042284485254360439636071161403654646941072555888418506589420775251098376118674344860762274538808633298677202006601 = (107067875058071027549939936600841316248215022974313906131353767254365221932201219301621132943211576709266131235401 : Int) * 1014464465042284485254360439636071161403654646941072555888418506589420775251098376118674344860762274538808633298677202006601 := rfl
  have hBridge19 : (q11EdgeS002G018082P07LogP4 * (q11EdgeS002G018082P07LogY ^ 2)) = q11EdgeS002G018082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P07LogY ^ 2) 4 q11EdgeS002G018082P07LogP4 q11EdgeS002G018082P07LogP5 q11EdgeS002G018082P07LogP4_exact hBridge19
theorem q11EdgeS002G018082P07LogP6_exact : (q11EdgeS002G018082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G018082P07LogP6 := by
  have hBridge1 : q11EdgeS002G018082P07LogP6 = N3.frac (4321067197623403991674108436859103043604721291447048027351195635017489193097333655993487659727440246674333920564567989988360565727893681) (4050272160250306981807313760971194671973482294695381873054465793369553378216627105885470535958584219529044702461996358444518230346678917060734163121) := rfl
  have hBridge2 : q11EdgeS002G018082P07LogP5 = N3.frac (107067875058071027549939936600841316248215022974313906131353767254365221932201219301621132943211576709266131235401) (1014464465042284485254360439636071161403654646941072555888418506589420775251098376118674344860762274538808633298677202006601) := rfl
  have hBridge3 : q11EdgeS002G018082P07LogY = N3.frac (-200893515341) (1998129740211) := rfl
  have hInt4 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200893515341 : Int) * (-200893515341 : Int) * (3992522458715678350324521 : Int) = (40358204506064602346281 : Int) * 1998129740211 * 1998129740211 := rfl
  have hBridge8 : (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogY) = N3.frac (40358204506064602346281) (3992522458715678350324521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P07LogY ^ 2) = (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogY) := pow_two q11EdgeS002G018082P07LogY
  have hBridge10 : (q11EdgeS002G018082P07LogY ^ 2) = N3.frac (40358204506064602346281) (3992522458715678350324521) := hBridge9.trans hBridge8
  have hInt11 : (1014464465042284485254360439636071161403654646941072555888418506589420775251098376118674344860762274538808633298677202006601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4050272160250306981807313760971194671973482294695381873054465793369553378216627105885470535958584219529044702461996358444518230346678917060734163121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107067875058071027549939936600841316248215022974313906131353767254365221932201219301621132943211576709266131235401 : Int) * (40358204506064602346281 : Int) * (4050272160250306981807313760971194671973482294695381873054465793369553378216627105885470535958584219529044702461996358444518230346678917060734163121 : Int) = (4321067197623403991674108436859103043604721291447048027351195635017489193097333655993487659727440246674333920564567989988360565727893681 : Int) * 1014464465042284485254360439636071161403654646941072555888418506589420775251098376118674344860762274538808633298677202006601 * 3992522458715678350324521 := rfl
  have hBridge15 : (q11EdgeS002G018082P07LogP5 * (q11EdgeS002G018082P07LogY ^ 2)) = N3.frac (4321067197623403991674108436859103043604721291447048027351195635017489193097333655993487659727440246674333920564567989988360565727893681) (4050272160250306981807313760971194671973482294695381873054465793369553378216627105885470535958584219529044702461996358444518230346678917060734163121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4050272160250306981807313760971194671973482294695381873054465793369553378216627105885470535958584219529044702461996358444518230346678917060734163121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4050272160250306981807313760971194671973482294695381873054465793369553378216627105885470535958584219529044702461996358444518230346678917060734163121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4321067197623403991674108436859103043604721291447048027351195635017489193097333655993487659727440246674333920564567989988360565727893681 : Int) * 4050272160250306981807313760971194671973482294695381873054465793369553378216627105885470535958584219529044702461996358444518230346678917060734163121 = (4321067197623403991674108436859103043604721291447048027351195635017489193097333655993487659727440246674333920564567989988360565727893681 : Int) * 4050272160250306981807313760971194671973482294695381873054465793369553378216627105885470535958584219529044702461996358444518230346678917060734163121 := rfl
  have hBridge19 : (q11EdgeS002G018082P07LogP5 * (q11EdgeS002G018082P07LogY ^ 2)) = q11EdgeS002G018082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P07LogY ^ 2) 5 q11EdgeS002G018082P07LogP5 q11EdgeS002G018082P07LogP6 q11EdgeS002G018082P07LogP5_exact hBridge19
def q11EdgeS002G018082P07LogPositive : QI := ⟨((270141182167 : Rat) / 549755813888), ((33767647771 : Rat) / 68719476736)⟩
theorem q11EdgeS002G018082P07LogPositive_exact : logPos q11EdgeS002G018082P07LogArgument q11EdgeS002G018082P07LogK = q11EdgeS002G018082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G018082P07LogArgument q11EdgeS002G018082P07LogK q11EdgeS002G018082P07LogDown q11EdgeS002G018082P07LogUp q11EdgeS002G018082P07LogY q11EdgeS002G018082P07LogH0 q11EdgeS002G018082P07LogP6 q11EdgeS002G018082P07LogPositive
    q11EdgeS002G018082P07LogDown_exact q11EdgeS002G018082P07LogUp_exact q11EdgeS002G018082P07LogY_exact q11EdgeS002G018082P07LogH0_exact q11EdgeS002G018082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P07LogDown = N3.frac (898618112435) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G018082P07LogUp = N3.frac (224654528109) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G018082P07LogY = N3.frac (-200893515341) (1998129740211) := rfl
  have hBridge7 : q11EdgeS002G018082P07LogH0 = N3.frac (391892873677126519847008673711762612825622050554740862005768114821866695008972061066603582525607212109269263824389405519033452) (390568819041279526822928769259887397140407039072312934017041125036926998471672874805689622771393475697441323819990722772541385) := rfl
  have hBridge8 : q11EdgeS002G018082P07LogP6 = N3.frac (4321067197623403991674108436859103043604721291447048027351195635017489193097333655993487659727440246674333920564567989988360565727893681) (4050272160250306981807313760971194671973482294695381873054465793369553378216627105885470535958584219529044702461996358444518230346678917060734163121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (898618112435 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 898618112434 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G018082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1998129740211 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1998129740210 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-200893515341 : Int) * 1 < (0 : Int) * 1998129740211 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200893515340 rfl
  have hBridge16 : q11EdgeS002G018082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G018082P07LogY) = N3.frac (200893515341) (1998129740211) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-200893515341) (1998129740211))
  have hInt18 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390568819041279526822928769259887397140407039072312934017041125036926998471672874805689622771393475697441323819990722772541385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (780407172925468931015731667919416767591274501272356369290365567816938111237975715378068133052903035437788774401853989021928239254296132235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-200893515341 : Int) * (391892873677126519847008673711762612825622050554740862005768114821866695008972061066603582525607212109269263824389405519033452 : Int) * (780407172925468931015731667919416767591274501272356369290365567816938111237975715378068133052903035437788774401853989021928239254296132235 : Int) = (-78728737030084391595682977965274045871834346770986710921635340805455326376041896882524115628873631991213725820404749367595816856854187132 : Int) * 1998129740211 * 390568819041279526822928769259887397140407039072312934017041125036926998471672874805689622771393475697441323819990722772541385 := rfl
  have hBridge22 : (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogH0) = N3.frac (-78728737030084391595682977965274045871834346770986710921635340805455326376041896882524115628873631991213725820404749367595816856854187132) (780407172925468931015731667919416767591274501272356369290365567816938111237975715378068133052903035437788774401853989021928239254296132235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (780407172925468931015731667919416767591274501272356369290365567816938111237975715378068133052903035437788774401853989021928239254296132235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (780407172925468931015731667919416767591274501272356369290365567816938111237975715378068133052903035437788774401853989021928239254296132235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-78728737030084391595682977965274045871834346770986710921635340805455326376041896882524115628873631991213725820404749367595816856854187132 : Int) * (780407172925468931015731667919416767591274501272356369290365567816938111237975715378068133052903035437788774401853989021928239254296132235 : Int) = (-157457474060168783191365955930548091743668693541973421843270681610910652752083793765048231257747263982427451640809498735191633713708374264 : Int) * 1 * 780407172925468931015731667919416767591274501272356369290365567816938111237975715378068133052903035437788774401853989021928239254296132235 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogH0)) = N3.frac (-157457474060168783191365955930548091743668693541973421843270681610910652752083793765048231257747263982427451640809498735191633713708374264) (780407172925468931015731667919416767591274501272356369290365567816938111237975715378068133052903035437788774401853989021928239254296132235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4050272160250306981807313760971194671973482294695381873054465793369553378216627105885470535958584219529044702461996358444518230346678917060734163121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8092969259344791650291647348469138560964681540180691525387758316758891697933086545563596031134420820422934284099394575799173247659663001013195569065896226958531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (200893515341 : Int) * (4321067197623403991674108436859103043604721291447048027351195635017489193097333655993487659727440246674333920564567989988360565727893681 : Int) * (8092969259344791650291647348469138560964681540180691525387758316758891697933086545563596031134420820422934284099394575799173247659663001013195569065896226958531 : Int) = (868074379355249188542023139532651747145904868703346874971841207898078202016800910126523329765548705073931125701894714877764247722496048035590460221 : Int) * 1998129740211 * 4050272160250306981807313760971194671973482294695381873054465793369553378216627105885470535958584219529044702461996358444518230346678917060734163121 := rfl
  have hBridge32 : ((-q11EdgeS002G018082P07LogY) * q11EdgeS002G018082P07LogP6) = N3.frac (868074379355249188542023139532651747145904868703346874971841207898078202016800910126523329765548705073931125701894714877764247722496048035590460221) (8092969259344791650291647348469138560964681540180691525387758316758891697933086545563596031134420820422934284099394575799173247659663001013195569065896226958531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1998129740211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-200893515341 : Int) * (-200893515341 : Int) * (3992522458715678350324521 : Int) = (40358204506064602346281 : Int) * 1998129740211 * 1998129740211 := rfl
  have hBridge37 : (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogY) = N3.frac (40358204506064602346281) (3992522458715678350324521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G018082P07LogY ^ 2) = (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogY) := pow_two q11EdgeS002G018082P07LogY
  have hBridge39 : (q11EdgeS002G018082P07LogY ^ 2) = N3.frac (40358204506064602346281) (3992522458715678350324521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3992522458715678350324521 - (40358204506064602346281 : Int) * 1) * (3992522458715678350324521 : Int) = (3952164254209613747978240 : Int) * 1 * 3992522458715678350324521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G018082P07LogY ^ 2)) = N3.frac (3952164254209613747978240) (3992522458715678350324521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8092969259344791650291647348469138560964681540180691525387758316758891697933086545563596031134420820422934284099394575799173247659663001013195569065896226958531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3992522458715678350324521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8011161902765763604711627576134598076203737027961583980530777656959622782674029948733027032106594842564360934953086032528171424391277089261404432684437618032640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3952164254209613747978240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (868074379355249188542023139532651747145904868703346874971841207898078202016800910126523329765548705073931125701894714877764247722496048035590460221 : Int) * 3992522458715678350324521 * (8011161902765763604711627576134598076203737027961583980530777656959622782674029948733027032106594842564360934953086032528171424391277089261404432684437618032640 : Int) = (868074379355249188542023139532651747145904868703346874971841207898078202016800910126523329765548705073931125701894714877764247722496048035590460221 : Int) * 8092969259344791650291647348469138560964681540180691525387758316758891697933086545563596031134420820422934284099394575799173247659663001013195569065896226958531 * (3952164254209613747978240 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G018082P07LogY) * q11EdgeS002G018082P07LogP6) / ((1 : Rat) - (q11EdgeS002G018082P07LogY ^ 2))) = N3.frac (868074379355249188542023139532651747145904868703346874971841207898078202016800910126523329765548705073931125701894714877764247722496048035590460221) (8011161902765763604711627576134598076203737027961583980530777656959622782674029948733027032106594842564360934953086032528171424391277089261404432684437618032640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8011161902765763604711627576134598076203737027961583980530777656959622782674029948733027032106594842564360934953086032528171424391277089261404432684437618032640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4005580951382881802355813788067299038101868513980791990265388828479811391337014974366513516053297421282180467476543016264085712195638544630702216342218809016320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (868074379355249188542023139532651747145904868703346874971841207898078202016800910126523329765548705073931125701894714877764247722496048035590460221 : Int) * (4005580951382881802355813788067299038101868513980791990265388828479811391337014974366513516053297421282180467476543016264085712195638544630702216342218809016320 : Int) = (868074379355249188542023139532651747145904868703346874971841207898078202016800910126523329765548705073931125701894714877764247722496048035590460221 : Int) * 1 * 8011161902765763604711627576134598076203737027961583980530777656959622782674029948733027032106594842564360934953086032528171424391277089261404432684437618032640 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G018082P07LogY) * q11EdgeS002G018082P07LogP6) / ((1 : Rat) - (q11EdgeS002G018082P07LogY ^ 2)))) = N3.frac (868074379355249188542023139532651747145904868703346874971841207898078202016800910126523329765548705073931125701894714877764247722496048035590460221) (4005580951382881802355813788067299038101868513980791990265388828479811391337014974366513516053297421282180467476543016264085712195638544630702216342218809016320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G018082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G018082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G018082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G018082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((224654528109 : Int) * 1099511627776 - (898618112435 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G018082P07LogUp - q11EdgeS002G018082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (898618112435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (898618112435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (898618112435 : Int) = (1 : Int) * 1099511627776 * (898618112435 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G018082P07LogUp - q11EdgeS002G018082P07LogDown) / q11EdgeS002G018082P07LogDown) = N3.frac (1) (898618112435) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (780407172925468931015731667919416767591274501272356369290365567816938111237975715378068133052903035437788774401853989021928239254296132235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4005580951382881802355813788067299038101868513980791990265388828479811391337014974366513516053297421282180467476543016264085712195638544630702216342218809016320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (308429733256481898781397661681182025933843875576520983250434939792945477132950153026221540736103901438727895995693812252334599839064167936564070658350848294256640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-157457474060168783191365955930548091743668693541973421843270681610910652752083793765048231257747263982427451640809498735191633713708374264 : Int) * 4005580951382881802355813788067299038101868513980791990265388828479811391337014974366513516053297421282180467476543016264085712195638544630702216342218809016320 - (868074379355249188542023139532651747145904868703346874971841207898078202016800910126523329765548705073931125701894714877764247722496048035590460221 : Int) * 780407172925468931015731667919416767591274501272356369290365567816938111237975715378068133052903035437788774401853989021928239254296132235) * (308429733256481898781397661681182025933843875576520983250434939792945477132950153026221540736103901438727895995693812252334599839064167936564070658350848294256640 : Int) = (-62229780053940497869263459585822117917464097328435987682319296890006423041634190353112201388085706804395063955396131930393425296981614816587648237184089190238553 : Int) * 780407172925468931015731667919416767591274501272356369290365567816938111237975715378068133052903035437788774401853989021928239254296132235 * 4005580951382881802355813788067299038101868513980791990265388828479811391337014974366513516053297421282180467476543016264085712195638544630702216342218809016320 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082P07LogY) * q11EdgeS002G018082P07LogP6) / ((1 : Rat) - (q11EdgeS002G018082P07LogY ^ 2))))) = N3.frac (-62229780053940497869263459585822117917464097328435987682319296890006423041634190353112201388085706804395063955396131930393425296981614816587648237184089190238553) (308429733256481898781397661681182025933843875576520983250434939792945477132950153026221540736103901438727895995693812252334599839064167936564070658350848294256640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G018082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (308429733256481898781397661681182025933843875576520983250434939792945477132950153026221540736103901438727895995693812252334599839064167936564070658350848294256640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (29414151502273740652217641990774347871193301732685182881396764735502765382094397833463815759287252563355245208329564309342823013216416162163168969950756864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-62229780053940497869263459585822117917464097328435987682319296890006423041634190353112201388085706804395063955396131930393425296981614816587648237184089190238553 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 308429733256481898781397661681182025933843875576520983250434939792945477132950153026221540736103901438727895995693812252334599839064167936564070658350848294256640) * (29414151502273740652217641990774347871193301732685182881396764735502765382094397833463815759287252563355245208329564309342823013216416162163168969950756864000000000000000000000 : Int) = (14453641887058823529606942930325760969071999121239236197510948813200129040623980942211360655851836796448258302261513649553291129981991788405210509102779743973595033201900572663 : Int) * 308429733256481898781397661681182025933843875576520983250434939792945477132950153026221540736103901438727895995693812252334599839064167936564070658350848294256640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082P07LogY) * q11EdgeS002G018082P07LogP6) / ((1 : Rat) - (q11EdgeS002G018082P07LogY ^ 2))))) + ((q11EdgeS002G018082P07LogK : Rat) * L2.lo)) = N3.frac (14453641887058823529606942930325760969071999121239236197510948813200129040623980942211360655851836796448258302261513649553291129981991788405210509102779743973595033201900572663) (29414151502273740652217641990774347871193301732685182881396764735502765382094397833463815759287252563355245208329564309342823013216416162163168969950756864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (780407172925468931015731667919416767591274501272356369290365567816938111237975715378068133052903035437788774401853989021928239254296132235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4005580951382881802355813788067299038101868513980791990265388828479811391337014974366513516053297421282180467476543016264085712195638544630702216342218809016320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (102809911085493966260465887227060675311281291858840327750144979930981825710983384342073846912034633812909298665231270750778199946354722645521356886116949431418880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-157457474060168783191365955930548091743668693541973421843270681610910652752083793765048231257747263982427451640809498735191633713708374264 : Int) * 4005580951382881802355813788067299038101868513980791990265388828479811391337014974366513516053297421282180467476543016264085712195638544630702216342218809016320 + (868074379355249188542023139532651747145904868703346874971841207898078202016800910126523329765548705073931125701894714877764247722496048035590460221 : Int) * 780407172925468931015731667919416767591274501272356369290365567816938111237975715378068133052903035437788774401853989021928239254296132235) * (102809911085493966260465887227060675311281291858840327750144979930981825710983384342073846912034633812909298665231270750778199946354722645521356886116949431418880 : Int) = (-20743260017935604804947583736928882117992022986458506110846327157086919831872628770000538015975407403870389818271582179011777836963479707479461281928869419788173 : Int) * 780407172925468931015731667919416767591274501272356369290365567816938111237975715378068133052903035437788774401853989021928239254296132235 * 4005580951382881802355813788067299038101868513980791990265388828479811391337014974366513516053297421282180467476543016264085712195638544630702216342218809016320 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082P07LogY) * q11EdgeS002G018082P07LogP6) / ((1 : Rat) - (q11EdgeS002G018082P07LogY ^ 2))))) = N3.frac (-20743260017935604804947583736928882117992022986458506110846327157086919831872628770000538015975407403870389818271582179011777836963479707479461281928869419788173) (102809911085493966260465887227060675311281291858840327750144979930981825710983384342073846912034633812909298665231270750778199946354722645521356886116949431418880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (102809911085493966260465887227060675311281291858840327750144979930981825710983384342073846912034633812909298665231270750778199946354722645521356886116949431418880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (898618112435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (20561982217098793252093177445412135062256258371768065550028995986196365142196676868414769382406926762581859733046254150155639989270944529104271377223389886283776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-20743260017935604804947583736928882117992022986458506110846327157086919831872628770000538015975407403870389818271582179011777836963479707479461281928869419788173 : Int) * 898618112435 + (1 : Int) * 102809911085493966260465887227060675311281291858840327750144979930981825710983384342073846912034633812909298665231270750778199946354722645521356886116949431418880) * (20561982217098793252093177445412135062256258371768065550028995986196365142196676868414769382406926762581859733046254150155639989270944529104271377223389886283776 : Int) = (-4148652003564239180695347449778597176151532346376212408581307801158461000415472310227533799533148206954791809925876581185698433520115164095872183832311329425385 : Int) * 102809911085493966260465887227060675311281291858840327750144979930981825710983384342073846912034633812909298665231270750778199946354722645521356886116949431418880 * 898618112435 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082P07LogY) * q11EdgeS002G018082P07LogP6) / ((1 : Rat) - (q11EdgeS002G018082P07LogY ^ 2))))) + ((q11EdgeS002G018082P07LogUp - q11EdgeS002G018082P07LogDown) / q11EdgeS002G018082P07LogDown)) = N3.frac (-4148652003564239180695347449778597176151532346376212408581307801158461000415472310227533799533148206954791809925876581185698433520115164095872183832311329425385) (20561982217098793252093177445412135062256258371768065550028995986196365142196676868414769382406926762581859733046254150155639989270944529104271377223389886283776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G018082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (20561982217098793252093177445412135062256258371768065550028995986196365142196676868414769382406926762581859733046254150155639989270944529104271377223389886283776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (9804717167424580217405880663591449290397767244228394293798921578500921794031465944487938586429084187785081736109854769780941004405472054054389656650252288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4148652003564239180695347449778597176151532346376212408581307801158461000415472310227533799533148206954791809925876581185698433520115164095872183832311329425385 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 20561982217098793252093177445412135062256258371768065550028995986196365142196676868414769382406926762581859733046254150155639989270944529104271377223389886283776) * (9804717167424580217405880663591449290397767244228394293798921578500921794031465944487938586429084187785081736109854769780941004405472054054389656650252288000000000000000000000 : Int) = (4817880629034768408869202152045322847780511070887232364970713627360897512679604054899035675777638437265545442033315546671123335815924052638680783191300937174571543566561120259 : Int) * 20561982217098793252093177445412135062256258371768065550028995986196365142196676868414769382406926762581859733046254150155639989270944529104271377223389886283776 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082P07LogY) * q11EdgeS002G018082P07LogP6) / ((1 : Rat) - (q11EdgeS002G018082P07LogY ^ 2))))) + ((q11EdgeS002G018082P07LogUp - q11EdgeS002G018082P07LogDown) / q11EdgeS002G018082P07LogDown)) + ((q11EdgeS002G018082P07LogK : Rat) * L2.hi)) = N3.frac (4817880629034768408869202152045322847780511070887232364970713627360897512679604054899035675777638437265545442033315546671123335815924052638680783191300937174571543566561120259) (9804717167424580217405880663591449290397767244228394293798921578500921794031465944487938586429084187785081736109854769780941004405472054054389656650252288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (29414151502273740652217641990774347871193301732685182881396764735502765382094397833463815759287252563355245208329564309342823013216416162163168969950756864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (540282364334 : Int) * 29414151502273740652217641990774347871193301732685182881396764735502765382094397833463815759287252563355245208329564309342823013216416162163168969950756864000000000000000000000 ≤ (14453641887058823529606942930325760969071999121239236197510948813200129040623980942211360655851836796448258302261513649553291129981991788405210509102779743973595033201900572663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4488831639180715671689513724924195857184712193977213548101006276474346272177780490369782345743652163041699134139362249850734720471086964600703548108712742450463905601697087488 rfl
  have hInt115 : (14453641887058823529606942930325760969071999121239236197510948813200129040623980942211360655851836796448258302261513649553291129981991788405210509102779743973595033201900572663 : Int) * 1099511627776 < ((540282364334 : Int)+1) * 29414151502273740652217641990774347871193301732685182881396764735502765382094397833463815759287252563355245208329564309342823013216416162163168969950756864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24925319863093024980528128265850152014008589538707969333295758459028419109916617343094033413543600400313546074190202059492088292745329197562465421842044121549536094398302912511 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082P07LogY) * q11EdgeS002G018082P07LogP6) / ((1 : Rat) - (q11EdgeS002G018082P07LogY ^ 2))))) + ((q11EdgeS002G018082P07LogK : Rat) * L2.lo))) = N3.frac (540282364334) 1099511627776 := root129_rdn_cert (540282364334 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9804717167424580217405880663591449290397767244228394293798921578500921794031465944487938586429084187785081736109854769780941004405472054054389656650252288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((540282364336 : Int)-1) * 9804717167424580217405880663591449290397767244228394293798921578500921794031465944487938586429084187785081736109854769780941004405472054054389656650252288000000000000000000000 < (4817880629034768408869202152045322847780511070887232364970713627360897512679604054899035675777638437265545442033315546671123335815924052638680783191300937174571543566561120259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8360778280040448411708196985229897003675530350195483482197583322410742083231462840784062993737640103889347631890201216087643842072049527550671101004119662238517938567180713983 rfl
  have hInt119 : (4817880629034768408869202152045322847780511070887232364970713627360897512679604054899035675777638437265545442033315546671123335815924052638680783191300937174571543566561120259 : Int) * 1099511627776 ≤ (540282364336 : Int) * 9804717167424580217405880663591449290397767244228394293798921578500921794031465944487938586429084187785081736109854769780941004405472054054389656650252288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1443938887384131805697683678361552286722236894032910811601338256090179710800003103703875592691444083895734104219653553693297162333422526503718555646132625761482061432819286016 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082P07LogY) * q11EdgeS002G018082P07LogP6) / ((1 : Rat) - (q11EdgeS002G018082P07LogY ^ 2))))) + ((q11EdgeS002G018082P07LogUp - q11EdgeS002G018082P07LogDown) / q11EdgeS002G018082P07LogDown)) + ((q11EdgeS002G018082P07LogK : Rat) * L2.hi))) = N3.frac (540282364336) 1099511627776 := root129_rup_cert (540282364336 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G018082P07LogPositive.lo = N3.frac (270141182167) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G018082P07LogPositive.hi = N3.frac (33767647771) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (540282364334 : Int) * 549755813888 = (270141182167 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082P07LogY) * q11EdgeS002G018082P07LogP6) / ((1 : Rat) - (q11EdgeS002G018082P07LogY ^ 2))))) + ((q11EdgeS002G018082P07LogK : Rat) * L2.lo))) = q11EdgeS002G018082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (540282364336 : Int) * 68719476736 = (33767647771 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G018082P07LogY * q11EdgeS002G018082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082P07LogY) * q11EdgeS002G018082P07LogP6) / ((1 : Rat) - (q11EdgeS002G018082P07LogY ^ 2))))) + ((q11EdgeS002G018082P07LogUp - q11EdgeS002G018082P07LogDown) / q11EdgeS002G018082P07LogDown)) + ((q11EdgeS002G018082P07LogK : Rat) * L2.hi))) = q11EdgeS002G018082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G018082P07LogValue : QI := ⟨((270141182167 : Rat) / 549755813888), ((33767647771 : Rat) / 68719476736)⟩
theorem q11EdgeS002G018082P07LogValue_exact : logI q11EdgeS002G018082P07LogArgument = q11EdgeS002G018082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G018082P07LogArgument q11EdgeS002G018082P07LogK q11EdgeS002G018082P07LogPositive q11EdgeS002G018082P07LogValue q11EdgeS002G018082P07LogK_exact q11EdgeS002G018082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P07LogArgument = N3.frac (157676761460510878403692276340926382569) (96463353151197537609440837723062890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (96463353151197537609440837723062890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96463353151197537609440837723062890624 rfl
  have hInt7 : (0 : Int) * 96463353151197537609440837723062890625 < (157676761460510878403692276340926382569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157676761460510878403692276340926382568 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G018082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082P07LogPositive.lo = N3.frac (270141182167) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G018082P07LogPositive.hi = N3.frac (33767647771) (68719476736) := rfl
  have hBridge11 : q11EdgeS002G018082P07LogValue.lo = N3.frac (270141182167) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G018082P07LogValue.hi = N3.frac (33767647771) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (270141182167 : Int) * 549755813888 = (270141182167 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G018082P07LogPositive.lo = q11EdgeS002G018082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33767647771 : Int) * 68719476736 = (33767647771 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS002G018082P07LogPositive.hi = q11EdgeS002G018082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G018082P07AtanMagnitude : Rat := ((12442323287856437587 : Rat) / 1692735260156250000)
def q11EdgeS002G018082P07AtanReduced : Rat := ((1692735260156250000 : Rat) / 12442323287856437587)
def q11EdgeS002G018082P07AtanRatio : Rat := ((-5671382247231437587 : Rat) / 51462028411582000348)
def q11EdgeS002G018082P07AtanDown : Rat := ((-60585939953 : Rat) / 549755813888)
def q11EdgeS002G018082P07AtanUp : Rat := ((-121171879905 : Rat) / 1099511627776)
def q11EdgeS002G018082P07AtanIndex : Nat := 1
theorem q11EdgeS002G018082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G018082P07AtanArgument = q11EdgeS002G018082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G018082P07AtanArgument = N3.frac (12442323287856437587) (1692735260156250000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1692735260156250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1692735260156249999 rfl
  have hInt5 : (0 : Int) * 1692735260156250000 ≤ (12442323287856437587 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12442323287856437587 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G018082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G018082P07AtanMagnitude = N3.frac (12442323287856437587) (1692735260156250000) := rfl
  have hInt8 : (1692735260156250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1692735260156250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12442323287856437587 : Int) * 1692735260156250000 = (12442323287856437587 : Int) * 1692735260156250000 := rfl
  have hBridge11 : q11EdgeS002G018082P07AtanArgument = q11EdgeS002G018082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G018082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G018082P07AtanMagnitude = q11EdgeS002G018082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G018082P07AtanMagnitude = N3.frac (12442323287856437587) (1692735260156250000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1692735260156250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1692735260156249999 rfl
  have hInt5 : (1 : Int) * 1692735260156250000 < (12442323287856437587 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10749588027700187586 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G018082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1692735260156250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12442323287856437587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12442323287856437587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1692735260156250000 * (12442323287856437587 : Int) = (1692735260156250000 : Int) * 1 * (12442323287856437587 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G018082P07AtanMagnitude) = N3.frac (1692735260156250000) (12442323287856437587) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G018082P07AtanReduced = N3.frac (1692735260156250000) (12442323287856437587) := rfl
  have hInt14 : (12442323287856437587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12442323287856437587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1692735260156250000 : Int) * 12442323287856437587 = (1692735260156250000 : Int) * 12442323287856437587 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G018082P07AtanMagnitude) = q11EdgeS002G018082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G018082P07AtanIndex_exact : atIdx q11EdgeS002G018082P07AtanReduced = q11EdgeS002G018082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G018082P07AtanReduced = N3.frac (1692735260156250000) (12442323287856437587) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (12442323287856437587 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12442323287856437586 rfl
  have hInt12 : (1 : Int) * 12442323287856437587 ≤ (1692735260156250000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1099558793393562413 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G018082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (12442323287856437587 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12442323287856437586 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1692735260156250000 : Int) * 8 < (3 : Int) * 12442323287856437587 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23785087782319312760 rfl
  have hBridge25 : q11EdgeS002G018082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G018082P07AtanIndex]
theorem q11EdgeS002G018082P07AtanRatio_exact : (q11EdgeS002G018082P07AtanReduced - (q11EdgeS002G018082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G018082P07AtanReduced * ((q11EdgeS002G018082P07AtanIndex : Rat) / 4)) = q11EdgeS002G018082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G018082P07AtanReduced = N3.frac (1692735260156250000) (12442323287856437587) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G018082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G018082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G018082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G018082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12442323287856437587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49769293151425750348 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1692735260156250000 : Int) * 4 - (1 : Int) * 12442323287856437587) * (49769293151425750348 : Int) = (-5671382247231437587 : Int) * 12442323287856437587 * 4 := rfl
  have hBridge16 : (q11EdgeS002G018082P07AtanReduced - ((q11EdgeS002G018082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-5671382247231437587) (49769293151425750348) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12442323287856437587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12442323287856437587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1692735260156250000 : Int) * (1 : Int) * (12442323287856437587 : Int) = (423183815039062500 : Int) * 12442323287856437587 * 4 := rfl
  have hBridge22 : (q11EdgeS002G018082P07AtanReduced * ((q11EdgeS002G018082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (423183815039062500) (12442323287856437587) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12442323287856437587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12442323287856437587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 12442323287856437587 + (423183815039062500 : Int) * 1) * (12442323287856437587 : Int) = (12865507102895500087 : Int) * 1 * 12442323287856437587 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G018082P07AtanReduced * ((q11EdgeS002G018082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12865507102895500087) (12442323287856437587) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (49769293151425750348 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12442323287856437587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51462028411582000348 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12865507102895500087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-5671382247231437587 : Int) * 12442323287856437587 * (51462028411582000348 : Int) = (-5671382247231437587 : Int) * 49769293151425750348 * (12865507102895500087 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G018082P07AtanReduced - ((q11EdgeS002G018082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082P07AtanReduced * ((q11EdgeS002G018082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5671382247231437587) (51462028411582000348) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G018082P07AtanRatio = N3.frac (-5671382247231437587) (51462028411582000348) := rfl
  have hInt35 : (51462028411582000348 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (51462028411582000348 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-5671382247231437587 : Int) * 51462028411582000348 = (-5671382247231437587 : Int) * 51462028411582000348 := rfl
  have hBridge38 : ((q11EdgeS002G018082P07AtanReduced - ((q11EdgeS002G018082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082P07AtanReduced * ((q11EdgeS002G018082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G018082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G018082P07AtanDown_exact : rdn q11EdgeS002G018082P07AtanRatio = q11EdgeS002G018082P07AtanDown := by
  have hBridge1 : q11EdgeS002G018082P07AtanRatio = N3.frac (-5671382247231437587) (51462028411582000348) := rfl
  have hInt2 : 0 < (51462028411582000348 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-121171879906 : Int) * 51462028411582000348 ≤ (-5671382247231437587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14027274956186590776 rfl
  have hInt4 : (-5671382247231437587 : Int) * 1099511627776 < ((-121171879906 : Int)+1) * 51462028411582000348 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37434753455395409571 rfl
  have hBridge5 : (rdn q11EdgeS002G018082P07AtanRatio) = N3.frac (-121171879906) 1099511627776 := root129_rdn_cert (-121171879906 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082P07AtanDown = N3.frac (-60585939953) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-121171879906 : Int) * 549755813888 = (-60585939953 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G018082P07AtanRatio) = q11EdgeS002G018082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G018082P07AtanUp_exact : rup q11EdgeS002G018082P07AtanRatio = q11EdgeS002G018082P07AtanUp := by
  have hBridge1 : q11EdgeS002G018082P07AtanRatio = N3.frac (-5671382247231437587) (51462028411582000348) := rfl
  have hInt2 : 0 < (51462028411582000348 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-121171879905 : Int)-1) * 51462028411582000348 < (-5671382247231437587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14027274956186590775 rfl
  have hInt4 : (-5671382247231437587 : Int) * 1099511627776 ≤ (-121171879905 : Int) * 51462028411582000348 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37434753455395409572 rfl
  have hBridge5 : (rup q11EdgeS002G018082P07AtanRatio) = N3.frac (-121171879905) 1099511627776 := root129_rup_cert (-121171879905 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082P07AtanUp = N3.frac (-121171879905) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-121171879905 : Int) * 1099511627776 = (-121171879905 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G018082P07AtanRatio) = q11EdgeS002G018082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G018082P07AtanH0 : Rat := ((113021694026813887032050416137807738049219357563352329206741963922575584116795893867779265580147696726368496059983063481 : Rat) / (45 * 2 ^ 390))
def q11EdgeS002G018082P07AtanH1 : Rat := ((124251306549424003321180863147963257219018943247519154703525545722574396824452444661634038684711 : Rat) / (45 * 2 ^ 312))
def q11EdgeS002G018082P07AtanH2 : Rat := ((246327579323788373627794184299400622222484947547929453928795293456204281 : Rat) / (45 * 2 ^ 234))
def q11EdgeS002G018082P07AtanH3 : Rat := ((814406124469660168733997855168770740350479733725 : Rat) / (63 * 2 ^ 156))
def q11EdgeS002G018082P07AtanH4 : Rat := ((299228190805484866878373 : Rat) / (9 * 2 ^ 78))
def q11EdgeS002G018082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082P07AtanP1 : Rat := ((3670656119988521642209 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G018082P07AtanP2 : Rat := ((13473716351209188191453964090857578210399681 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G018082P07AtanP3 : Rat := ((49457379383555419898138598910818444698042107393974986984369735329 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G018082P07AtanP4 : Rat := ((181541032312841839912302548568952982626543996514505262835245421829862899533261764901761 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G018082P07AtanP5 : Rat := ((666374701288166861343519322313716354955261797886383332872605611013592408895654552609330747984517461276030049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G018082P07AtanP6 : Rat := ((2446032375488932685927524294960085096519985358344791194760613130951691559872728641107755985053558753509298765116736619685510738241 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G018082P07AtanH6_exact : hsum (-q11EdgeS002G018082P07AtanDown ^ 2) 6 0 = q11EdgeS002G018082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G018082P07AtanDown = N3.frac (-60585939953) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60585939953 : Int) * (-60585939953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3670656119988521642209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanDown) = N3.frac (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P07AtanDown ^ 2) = (q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanDown) := pow_two q11EdgeS002G018082P07AtanDown
  have hBridge8 : (q11EdgeS002G018082P07AtanDown ^ 2) = N3.frac (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P07AtanDown ^ 2)) = N3.frac (-3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G018082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G018082P07AtanH5_exact : hsum (-q11EdgeS002G018082P07AtanDown ^ 2) 5 1 = q11EdgeS002G018082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G018082P07AtanDown = N3.frac (-60585939953) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60585939953 : Int) * (-60585939953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3670656119988521642209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanDown) = N3.frac (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P07AtanDown ^ 2) = (q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanDown) := pow_two q11EdgeS002G018082P07AtanDown
  have hBridge8 : (q11EdgeS002G018082P07AtanDown ^ 2) = N3.frac (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P07AtanDown ^ 2)) = N3.frac (-3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3670656119988521642209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P07AtanDown ^ 2)) * q11EdgeS002G018082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082P07AtanDown ^ 2)) * q11EdgeS002G018082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082P07AtanDown ^ 2)) * q11EdgeS002G018082P07AtanH6)) = q11EdgeS002G018082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P07AtanDown ^ 2) 5 0 q11EdgeS002G018082P07AtanH6 q11EdgeS002G018082P07AtanH5 q11EdgeS002G018082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f5b150c76d330ef8 : q11EdgeS002G018082P07AtanH4 = N3.frac (299228190805484866878373) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G018082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P07AtanH4_exact : hsum (-q11EdgeS002G018082P07AtanDown ^ 2) 4 2 = q11EdgeS002G018082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G018082P07AtanDown = N3.frac (-60585939953) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60585939953 : Int) * (-60585939953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3670656119988521642209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanDown) = N3.frac (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P07AtanDown ^ 2) = (q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanDown) := pow_two q11EdgeS002G018082P07AtanDown
  have hBridge8 : (q11EdgeS002G018082P07AtanDown ^ 2) = N3.frac (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P07AtanDown ^ 2)) = N3.frac (-3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P07AtanH4 = N3.frac (299228190805484866878373) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f5b150c76d330ef8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-3670656119988521642209 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-333696010908047422019 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P07AtanDown ^ 2)) * q11EdgeS002G018082P07AtanH5) = N3.frac (-333696010908047422019) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-333696010908047422019 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (299228190805484866878373 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082P07AtanDown ^ 2)) * q11EdgeS002G018082P07AtanH5)) = N3.frac (299228190805484866878373) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (299228190805484866878373 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (299228190805484866878373 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082P07AtanDown ^ 2)) * q11EdgeS002G018082P07AtanH5)) = q11EdgeS002G018082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P07AtanDown ^ 2) 4 1 q11EdgeS002G018082P07AtanH5 q11EdgeS002G018082P07AtanH4 q11EdgeS002G018082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d3c605c7595615ab : q11EdgeS002G018082P07AtanH3 = N3.frac (814406124469660168733997855168770740350479733725) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G018082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P07AtanH3_exact : hsum (-q11EdgeS002G018082P07AtanDown ^ 2) 3 3 = q11EdgeS002G018082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G018082P07AtanDown = N3.frac (-60585939953) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60585939953 : Int) * (-60585939953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3670656119988521642209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanDown) = N3.frac (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P07AtanDown ^ 2) = (q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanDown) := pow_two q11EdgeS002G018082P07AtanDown
  have hBridge8 : (q11EdgeS002G018082P07AtanDown ^ 2) = N3.frac (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P07AtanDown ^ 2)) = N3.frac (-3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P07AtanH3 = N3.frac (814406124469660168733997855168770740350479733725) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d3c605c7595615ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P07AtanH4 = N3.frac (299228190805484866878373) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f5b150c76d330ef8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-3670656119988521642209 : Int) * (299228190805484866878373 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-1098363789853246107939266176305494029426045957 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P07AtanDown ^ 2)) * q11EdgeS002G018082P07AtanH4) = N3.frac (-1098363789853246107939266176305494029426045957) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-1098363789853246107939266176305494029426045957 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (814406124469660168733997855168770740350479733725 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082P07AtanDown ^ 2)) * q11EdgeS002G018082P07AtanH4)) = N3.frac (814406124469660168733997855168770740350479733725) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (814406124469660168733997855168770740350479733725 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (814406124469660168733997855168770740350479733725 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082P07AtanDown ^ 2)) * q11EdgeS002G018082P07AtanH4)) = q11EdgeS002G018082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P07AtanDown ^ 2) 3 2 q11EdgeS002G018082P07AtanH4 q11EdgeS002G018082P07AtanH3 q11EdgeS002G018082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ce362ed724631057 : q11EdgeS002G018082P07AtanH2 = N3.frac (246327579323788373627794184299400622222484947547929453928795293456204281) (((45 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G018082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P07AtanH2_exact : hsum (-q11EdgeS002G018082P07AtanDown ^ 2) 2 4 = q11EdgeS002G018082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G018082P07AtanDown = N3.frac (-60585939953) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60585939953 : Int) * (-60585939953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3670656119988521642209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanDown) = N3.frac (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P07AtanDown ^ 2) = (q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanDown) := pow_two q11EdgeS002G018082P07AtanDown
  have hBridge8 : (q11EdgeS002G018082P07AtanDown ^ 2) = N3.frac (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P07AtanDown ^ 2)) = N3.frac (-3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P07AtanH2 = N3.frac (246327579323788373627794184299400622222484947547929453928795293456204281) (((45 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ce362ed724631057
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P07AtanH3 = N3.frac (814406124469660168733997855168770740350479733725) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d3c605c7595615ab
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-3670656119988521642209 : Int) * (814406124469660168733997855168770740350479733725 : Int) * (((9 * 2 ^ 234 : Nat) : Int) : Int) = (-427057832134384543971405348514458813150995090040892411411115720114075 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P07AtanDown ^ 2)) * q11EdgeS002G018082P07AtanH3) = N3.frac (-427057832134384543971405348514458813150995090040892411411115720114075) (((9 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 234 : Nat) : Int) + (-427057832134384543971405348514458813150995090040892411411115720114075 : Int) * 5) * (((45 * 2 ^ 234 : Nat) : Int) : Int) = (246327579323788373627794184299400622222484947547929453928795293456204281 : Int) * 5 * ((9 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082P07AtanDown ^ 2)) * q11EdgeS002G018082P07AtanH3)) = N3.frac (246327579323788373627794184299400622222484947547929453928795293456204281) (((45 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (246327579323788373627794184299400622222484947547929453928795293456204281 : Int) * ((45 * 2 ^ 234 : Nat) : Int) = (246327579323788373627794184299400622222484947547929453928795293456204281 : Int) * ((45 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082P07AtanDown ^ 2)) * q11EdgeS002G018082P07AtanH3)) = q11EdgeS002G018082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P07AtanDown ^ 2) 2 3 q11EdgeS002G018082P07AtanH3 q11EdgeS002G018082P07AtanH2 q11EdgeS002G018082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_14d9af7b8ca88349 : q11EdgeS002G018082P07AtanH1 = N3.frac (124251306549424003321180863147963257219018943247519154703525545722574396824452444661634038684711) (((45 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G018082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P07AtanH1_exact : hsum (-q11EdgeS002G018082P07AtanDown ^ 2) 1 5 = q11EdgeS002G018082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G018082P07AtanDown = N3.frac (-60585939953) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60585939953 : Int) * (-60585939953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3670656119988521642209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanDown) = N3.frac (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P07AtanDown ^ 2) = (q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanDown) := pow_two q11EdgeS002G018082P07AtanDown
  have hBridge8 : (q11EdgeS002G018082P07AtanDown ^ 2) = N3.frac (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P07AtanDown ^ 2)) = N3.frac (-3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P07AtanH1 = N3.frac (124251306549424003321180863147963257219018943247519154703525545722574396824452444661634038684711) (((45 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_14d9af7b8ca88349
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P07AtanH2 = N3.frac (246327579323788373627794184299400622222484947547929453928795293456204281) (((45 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ce362ed724631057
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-3670656119988521642209 : Int) * (246327579323788373627794184299400622222484947547929453928795293456204281 : Int) * (((45 * 2 ^ 312 : Nat) : Int) : Int) = (-904183836566821819152439947908936995983274859315968535558923485758790233006962566273896096729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((45 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P07AtanDown ^ 2)) * q11EdgeS002G018082P07AtanH2) = N3.frac (-904183836566821819152439947908936995983274859315968535558923485758790233006962566273896096729) (((45 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 312 : Nat) : Int) + (-904183836566821819152439947908936995983274859315968535558923485758790233006962566273896096729 : Int) * 3) * (((45 * 2 ^ 312 : Nat) : Int) : Int) = (124251306549424003321180863147963257219018943247519154703525545722574396824452444661634038684711 : Int) * 3 * ((45 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082P07AtanDown ^ 2)) * q11EdgeS002G018082P07AtanH2)) = N3.frac (124251306549424003321180863147963257219018943247519154703525545722574396824452444661634038684711) (((45 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (124251306549424003321180863147963257219018943247519154703525545722574396824452444661634038684711 : Int) * ((45 * 2 ^ 312 : Nat) : Int) = (124251306549424003321180863147963257219018943247519154703525545722574396824452444661634038684711 : Int) * ((45 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082P07AtanDown ^ 2)) * q11EdgeS002G018082P07AtanH2)) = q11EdgeS002G018082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P07AtanDown ^ 2) 1 4 q11EdgeS002G018082P07AtanH2 q11EdgeS002G018082P07AtanH1 q11EdgeS002G018082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0289c317e556757e : q11EdgeS002G018082P07AtanH0 = N3.frac (113021694026813887032050416137807738049219357563352329206741963922575584116795893867779265580147696726368496059983063481) (((45 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G018082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P07AtanH0_exact : hsum (-q11EdgeS002G018082P07AtanDown ^ 2) 0 6 = q11EdgeS002G018082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G018082P07AtanDown = N3.frac (-60585939953) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60585939953 : Int) * (-60585939953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3670656119988521642209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanDown) = N3.frac (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P07AtanDown ^ 2) = (q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanDown) := pow_two q11EdgeS002G018082P07AtanDown
  have hBridge8 : (q11EdgeS002G018082P07AtanDown ^ 2) = N3.frac (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P07AtanDown ^ 2)) = N3.frac (-3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P07AtanH0 = N3.frac (113021694026813887032050416137807738049219357563352329206741963922575584116795893867779265580147696726368496059983063481) (((45 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0289c317e556757e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P07AtanH1 = N3.frac (124251306549424003321180863147963257219018943247519154703525545722574396824452444661634038684711) (((45 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_14d9af7b8ca88349
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-3670656119988521642209 : Int) * (124251306549424003321180863147963257219018943247519154703525545722574396824452444661634038684711 : Int) * (((45 * 2 ^ 390 : Nat) : Int) : Int) = (-456083818802213099313219350605869709410291535588157196949121081652094585116072693093821233920860319154592552100566599 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((45 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P07AtanDown ^ 2)) * q11EdgeS002G018082P07AtanH1) = N3.frac (-456083818802213099313219350605869709410291535588157196949121081652094585116072693093821233920860319154592552100566599) (((45 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 390 : Nat) : Int) + (-456083818802213099313219350605869709410291535588157196949121081652094585116072693093821233920860319154592552100566599 : Int) * 1) * (((45 * 2 ^ 390 : Nat) : Int) : Int) = (113021694026813887032050416137807738049219357563352329206741963922575584116795893867779265580147696726368496059983063481 : Int) * 1 * ((45 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082P07AtanDown ^ 2)) * q11EdgeS002G018082P07AtanH1)) = N3.frac (113021694026813887032050416137807738049219357563352329206741963922575584116795893867779265580147696726368496059983063481) (((45 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (113021694026813887032050416137807738049219357563352329206741963922575584116795893867779265580147696726368496059983063481 : Int) * ((45 * 2 ^ 390 : Nat) : Int) = (113021694026813887032050416137807738049219357563352329206741963922575584116795893867779265580147696726368496059983063481 : Int) * ((45 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082P07AtanDown ^ 2)) * q11EdgeS002G018082P07AtanH1)) = q11EdgeS002G018082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P07AtanDown ^ 2) 0 5 q11EdgeS002G018082P07AtanH1 q11EdgeS002G018082P07AtanH0 q11EdgeS002G018082P07AtanH1_exact hBridge33
theorem q11EdgeS002G018082P07AtanP0_exact : (q11EdgeS002G018082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G018082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G018082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d4e1abaf02a5b8db : q11EdgeS002G018082P07AtanP1 = N3.frac (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G018082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P07AtanP1_exact : (q11EdgeS002G018082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G018082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G018082P07AtanP1 = N3.frac (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d4e1abaf02a5b8db
  have hBridge2 : q11EdgeS002G018082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082P07AtanDown = N3.frac (-60585939953) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60585939953 : Int) * (-60585939953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3670656119988521642209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanDown) = N3.frac (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P07AtanDown ^ 2) = (q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanDown) := pow_two q11EdgeS002G018082P07AtanDown
  have hBridge10 : (q11EdgeS002G018082P07AtanDown ^ 2) = N3.frac (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3670656119988521642209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3670656119988521642209 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P07AtanP0 * (q11EdgeS002G018082P07AtanDown ^ 2)) = N3.frac (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3670656119988521642209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3670656119988521642209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P07AtanP0 * (q11EdgeS002G018082P07AtanDown ^ 2)) = q11EdgeS002G018082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P07AtanDown ^ 2) 0 q11EdgeS002G018082P07AtanP0 q11EdgeS002G018082P07AtanP1 q11EdgeS002G018082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d477d02ad0282cc5 : q11EdgeS002G018082P07AtanP2 = N3.frac (13473716351209188191453964090857578210399681) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G018082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P07AtanP2_exact : (q11EdgeS002G018082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G018082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G018082P07AtanP2 = N3.frac (13473716351209188191453964090857578210399681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d477d02ad0282cc5
  have hBridge2 : q11EdgeS002G018082P07AtanP1 = N3.frac (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d4e1abaf02a5b8db
  have hBridge3 : q11EdgeS002G018082P07AtanDown = N3.frac (-60585939953) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60585939953 : Int) * (-60585939953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3670656119988521642209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanDown) = N3.frac (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P07AtanDown ^ 2) = (q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanDown) := pow_two q11EdgeS002G018082P07AtanDown
  have hBridge10 : (q11EdgeS002G018082P07AtanDown ^ 2) = N3.frac (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3670656119988521642209 : Int) * (3670656119988521642209 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (13473716351209188191453964090857578210399681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P07AtanP1 * (q11EdgeS002G018082P07AtanDown ^ 2)) = N3.frac (13473716351209188191453964090857578210399681) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13473716351209188191453964090857578210399681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (13473716351209188191453964090857578210399681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P07AtanP1 * (q11EdgeS002G018082P07AtanDown ^ 2)) = q11EdgeS002G018082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P07AtanDown ^ 2) 1 q11EdgeS002G018082P07AtanP1 q11EdgeS002G018082P07AtanP2 q11EdgeS002G018082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f8466569776ed28e : q11EdgeS002G018082P07AtanP3 = N3.frac (49457379383555419898138598910818444698042107393974986984369735329) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G018082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P07AtanP3_exact : (q11EdgeS002G018082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G018082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G018082P07AtanP3 = N3.frac (49457379383555419898138598910818444698042107393974986984369735329) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f8466569776ed28e
  have hBridge2 : q11EdgeS002G018082P07AtanP2 = N3.frac (13473716351209188191453964090857578210399681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d477d02ad0282cc5
  have hBridge3 : q11EdgeS002G018082P07AtanDown = N3.frac (-60585939953) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60585939953 : Int) * (-60585939953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3670656119988521642209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanDown) = N3.frac (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P07AtanDown ^ 2) = (q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanDown) := pow_two q11EdgeS002G018082P07AtanDown
  have hBridge10 : (q11EdgeS002G018082P07AtanDown ^ 2) = N3.frac (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13473716351209188191453964090857578210399681 : Int) * (3670656119988521642209 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (49457379383555419898138598910818444698042107393974986984369735329 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P07AtanP2 * (q11EdgeS002G018082P07AtanDown ^ 2)) = N3.frac (49457379383555419898138598910818444698042107393974986984369735329) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49457379383555419898138598910818444698042107393974986984369735329 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (49457379383555419898138598910818444698042107393974986984369735329 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P07AtanP2 * (q11EdgeS002G018082P07AtanDown ^ 2)) = q11EdgeS002G018082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P07AtanDown ^ 2) 2 q11EdgeS002G018082P07AtanP2 q11EdgeS002G018082P07AtanP3 q11EdgeS002G018082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_530b456248d2bdba : q11EdgeS002G018082P07AtanP4 = N3.frac (181541032312841839912302548568952982626543996514505262835245421829862899533261764901761) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G018082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P07AtanP4_exact : (q11EdgeS002G018082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G018082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G018082P07AtanP4 = N3.frac (181541032312841839912302548568952982626543996514505262835245421829862899533261764901761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_530b456248d2bdba
  have hBridge2 : q11EdgeS002G018082P07AtanP3 = N3.frac (49457379383555419898138598910818444698042107393974986984369735329) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f8466569776ed28e
  have hBridge3 : q11EdgeS002G018082P07AtanDown = N3.frac (-60585939953) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60585939953 : Int) * (-60585939953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3670656119988521642209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanDown) = N3.frac (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P07AtanDown ^ 2) = (q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanDown) := pow_two q11EdgeS002G018082P07AtanDown
  have hBridge10 : (q11EdgeS002G018082P07AtanDown ^ 2) = N3.frac (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49457379383555419898138598910818444698042107393974986984369735329 : Int) * (3670656119988521642209 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (181541032312841839912302548568952982626543996514505262835245421829862899533261764901761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P07AtanP3 * (q11EdgeS002G018082P07AtanDown ^ 2)) = N3.frac (181541032312841839912302548568952982626543996514505262835245421829862899533261764901761) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (181541032312841839912302548568952982626543996514505262835245421829862899533261764901761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (181541032312841839912302548568952982626543996514505262835245421829862899533261764901761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P07AtanP3 * (q11EdgeS002G018082P07AtanDown ^ 2)) = q11EdgeS002G018082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P07AtanDown ^ 2) 3 q11EdgeS002G018082P07AtanP3 q11EdgeS002G018082P07AtanP4 q11EdgeS002G018082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7d522f19c702a0b5 : q11EdgeS002G018082P07AtanP5 = N3.frac (666374701288166861343519322313716354955261797886383332872605611013592408895654552609330747984517461276030049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G018082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P07AtanP5_exact : (q11EdgeS002G018082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G018082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G018082P07AtanP5 = N3.frac (666374701288166861343519322313716354955261797886383332872605611013592408895654552609330747984517461276030049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7d522f19c702a0b5
  have hBridge2 : q11EdgeS002G018082P07AtanP4 = N3.frac (181541032312841839912302548568952982626543996514505262835245421829862899533261764901761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_530b456248d2bdba
  have hBridge3 : q11EdgeS002G018082P07AtanDown = N3.frac (-60585939953) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60585939953 : Int) * (-60585939953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3670656119988521642209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanDown) = N3.frac (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P07AtanDown ^ 2) = (q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanDown) := pow_two q11EdgeS002G018082P07AtanDown
  have hBridge10 : (q11EdgeS002G018082P07AtanDown ^ 2) = N3.frac (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (181541032312841839912302548568952982626543996514505262835245421829862899533261764901761 : Int) * (3670656119988521642209 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (666374701288166861343519322313716354955261797886383332872605611013592408895654552609330747984517461276030049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P07AtanP4 * (q11EdgeS002G018082P07AtanDown ^ 2)) = N3.frac (666374701288166861343519322313716354955261797886383332872605611013592408895654552609330747984517461276030049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (666374701288166861343519322313716354955261797886383332872605611013592408895654552609330747984517461276030049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (666374701288166861343519322313716354955261797886383332872605611013592408895654552609330747984517461276030049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P07AtanP4 * (q11EdgeS002G018082P07AtanDown ^ 2)) = q11EdgeS002G018082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P07AtanDown ^ 2) 4 q11EdgeS002G018082P07AtanP4 q11EdgeS002G018082P07AtanP5 q11EdgeS002G018082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9227b6c7537f18bd : q11EdgeS002G018082P07AtanP6 = N3.frac (2446032375488932685927524294960085096519985358344791194760613130951691559872728641107755985053558753509298765116736619685510738241) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G018082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P07AtanP6_exact : (q11EdgeS002G018082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G018082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G018082P07AtanP6 = N3.frac (2446032375488932685927524294960085096519985358344791194760613130951691559872728641107755985053558753509298765116736619685510738241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9227b6c7537f18bd
  have hBridge2 : q11EdgeS002G018082P07AtanP5 = N3.frac (666374701288166861343519322313716354955261797886383332872605611013592408895654552609330747984517461276030049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7d522f19c702a0b5
  have hBridge3 : q11EdgeS002G018082P07AtanDown = N3.frac (-60585939953) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60585939953 : Int) * (-60585939953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3670656119988521642209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanDown) = N3.frac (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P07AtanDown ^ 2) = (q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanDown) := pow_two q11EdgeS002G018082P07AtanDown
  have hBridge10 : (q11EdgeS002G018082P07AtanDown ^ 2) = N3.frac (3670656119988521642209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (666374701288166861343519322313716354955261797886383332872605611013592408895654552609330747984517461276030049 : Int) * (3670656119988521642209 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2446032375488932685927524294960085096519985358344791194760613130951691559872728641107755985053558753509298765116736619685510738241 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P07AtanP5 * (q11EdgeS002G018082P07AtanDown ^ 2)) = N3.frac (2446032375488932685927524294960085096519985358344791194760613130951691559872728641107755985053558753509298765116736619685510738241) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2446032375488932685927524294960085096519985358344791194760613130951691559872728641107755985053558753509298765116736619685510738241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2446032375488932685927524294960085096519985358344791194760613130951691559872728641107755985053558753509298765116736619685510738241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P07AtanP5 * (q11EdgeS002G018082P07AtanDown ^ 2)) = q11EdgeS002G018082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P07AtanDown ^ 2) 5 q11EdgeS002G018082P07AtanP5 q11EdgeS002G018082P07AtanP6 q11EdgeS002G018082P07AtanP5_exact hBridge19
def q11EdgeS002G018082P07AtanSeries : QI := ⟨((-26903988992594088796412640356046190125099121636335226655589858554006895290819505978340343386098273019210775177135984373661322371904579358434638584548615581 : Rat) / (585 * 2 ^ 507)), ((-26903988992357823630722593717742970895399983721513455827591658972849762992511397630901680697640222816620581024011846081747552344966372990121912125485292131 : Rat) / (585 * 2 ^ 507))⟩
def q11EdgeS002G018082P07AtanShifted : QI := ⟨((3160771926010745074412996292063952924914639867998134901829309124192328952553358492846178353054027364808176849707739447307567296423144337114795786658142302792195143290611 : Rat) / (55789947509765625 * 2 ^ 507)), ((3160771926033277076497754060288835569201016172988776693843828233343457881804183045642040520966283058618593327116231125401352278794774983300390997248851535738940680122637 : Rat) / (55789947509765625 * 2 ^ 507))⟩
def q11EdgeS002G018082P07AtanPositive : QI := ⟨((33557618170196964860477452393688117646050849463951802898992677332226716939029417129074829196242598827235640175949561752049929325462359147253180069833723393465802813263603 : Rat) / (55789947509765625 * 2 ^ 507)), ((33557618170219496862679088427636831039480152769225900837494423955839222388168408518439065282056266545863360913856750569543938228135175257399980852633865179814415854285069 : Rat) / (55789947509765625 * 2 ^ 507))⟩
def q11EdgeS002G018082P07AtanValue : QI := ⟨((394609202469 : Rat) / 274877906944), ((789218404939 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_835752d624d29c77 : q11EdgeS002G018082P07AtanSeries.lo = N3.frac (-26903988992594088796412640356046190125099121636335226655589858554006895290819505978340343386098273019210775177135984373661322371904579358434638584548615581) (((585 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_62962489cf34d0ec : q11EdgeS002G018082P07AtanSeries.hi = N3.frac (-26903988992357823630722593717742970895399983721513455827591658972849762992511397630901680697640222816620581024011846081747552344966372990121912125485292131) (((585 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P07AtanSeries_exact : atser q11EdgeS002G018082P07AtanRatio = q11EdgeS002G018082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G018082P07AtanRatio q11EdgeS002G018082P07AtanDown q11EdgeS002G018082P07AtanUp q11EdgeS002G018082P07AtanH0 q11EdgeS002G018082P07AtanP6 q11EdgeS002G018082P07AtanSeries
    q11EdgeS002G018082P07AtanDown_exact q11EdgeS002G018082P07AtanUp_exact q11EdgeS002G018082P07AtanH0_exact q11EdgeS002G018082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P07AtanDown = N3.frac (-60585939953) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G018082P07AtanUp = N3.frac (-121171879905) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G018082P07AtanH0 = N3.frac (113021694026813887032050416137807738049219357563352329206741963922575584116795893867779265580147696726368496059983063481) (((45 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0289c317e556757e
  have hBridge7 : q11EdgeS002G018082P07AtanP6 = N3.frac (2446032375488932685927524294960085096519985358344791194760613130951691559872728641107755985053558753509298765116736619685510738241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9227b6c7537f18bd
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-60585939953 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60585939952 rfl
  have hBridge11 : q11EdgeS002G018082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt14 : (((45 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt15 : (-60585939953 : Int) * (113021694026813887032050416137807738049219357563352329206741963922575584116795893867779265580147696726368496059983063481 : Int) * (((45 * 2 ^ 429 : Nat) : Int) : Int) = (-6847525567694884931630331898593881790508757355858500610702356748978456680404096564630235505897268062735016374041050970256853156393 : Int) * 549755813888 * ((45 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanH0) = N3.frac (-6847525567694884931630331898593881790508757355858500610702356748978456680404096564630235505897268062735016374041050970256853156393) (((45 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G018082P07AtanDown) = N3.frac (60585939953) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-60585939953) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (60585939953 : Int) * (2446032375488932685927524294960085096519985358344791194760613130951691559872728641107755985053558753509298765116736619685510738241 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (148195170624466424725663995044400376189530042185116706796089635361302510590226041772417791513031276129071903010499655875582551331205926842673 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G018082P07AtanDown) * q11EdgeS002G018082P07AtanP6) = N3.frac (148195170624466424725663995044400376189530042185116706796089635361302510590226041772417791513031276129071903010499655875582551331205926842673) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (148195170624466424725663995044400376189530042185116706796089635361302510590226041772417791513031276129071903010499655875582551331205926842673 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (148195170624466424725663995044400376189530042185116706796089635361302510590226041772417791513031276129071903010499655875582551331205926842673 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G018082P07AtanDown) * q11EdgeS002G018082P07AtanP6) / (13 : Rat)) = N3.frac (148195170624466424725663995044400376189530042185116706796089635361302510590226041772417791513031276129071903010499655875582551331205926842673) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((45 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt33 : ((-6847525567694884931630331898593881790508757355858500610702356748978456680404096564630235505897268062735016374041050970256853156393 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (148195170624466424725663995044400376189530042185116706796089635361302510590226041772417791513031276129071903010499655875582551331205926842673 : Int) * ((45 * 2 ^ 429 : Nat) : Int)) * (((585 * 2 ^ 507 : Nat) : Int) : Int) = (-26903988992594088796412640356046190125099121636335226655589858554006895290819505978340343386098273019210775177135984373661322371904579358434638584548615581 : Int) * ((45 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanH0) - (((-q11EdgeS002G018082P07AtanDown) * q11EdgeS002G018082P07AtanP6) / (13 : Rat))) = N3.frac (-26903988992594088796412640356046190125099121636335226655589858554006895290819505978340343386098273019210775177135984373661322371904579358434638584548615581) (((585 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((45 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt38 : ((-6847525567694884931630331898593881790508757355858500610702356748978456680404096564630235505897268062735016374041050970256853156393 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (148195170624466424725663995044400376189530042185116706796089635361302510590226041772417791513031276129071903010499655875582551331205926842673 : Int) * ((45 * 2 ^ 429 : Nat) : Int)) * (((585 * 2 ^ 507 : Nat) : Int) : Int) = (-26903988992580751231056438377820880365545125602478168951793198050395247223636988752387223042338755417974602362284367902390377402875776928814830051132775011 : Int) * ((45 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanH0) + (((-q11EdgeS002G018082P07AtanDown) * q11EdgeS002G018082P07AtanP6) / (13 : Rat))) = N3.frac (-26903988992580751231056438377820880365545125602478168951793198050395247223636988752387223042338755417974602362284367902390377402875776928814830051132775011) (((585 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-121171879905 : Int) * 549755813888 - (-60585939953 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G018082P07AtanUp - q11EdgeS002G018082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt48 : ((-26903988992580751231056438377820880365545125602478168951793198050395247223636988752387223042338755417974602362284367902390377402875776928814830051132775011 : Int) * 1099511627776 + (1 : Int) * ((585 * 2 ^ 507 : Nat) : Int)) * (((585 * 2 ^ 507 : Nat) : Int) : Int) = (-26903988992357823630722593717742970895399983721513455827591658972849762992511397630901680697640222816620581024011846081747552344966372990121912125485292131 : Int) * ((585 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanH0) + (((-q11EdgeS002G018082P07AtanDown) * q11EdgeS002G018082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G018082P07AtanUp - q11EdgeS002G018082P07AtanDown)) = N3.frac (-26903988992357823630722593717742970895399983721513455827591658972849762992511397630901680697640222816620581024011846081747552344966372990121912125485292131) (((585 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G018082P07AtanSeries.lo = N3.frac (-26903988992594088796412640356046190125099121636335226655589858554006895290819505978340343386098273019210775177135984373661322371904579358434638584548615581) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_835752d624d29c77
  have hBridge53 : q11EdgeS002G018082P07AtanSeries.hi = N3.frac (-26903988992357823630722593717742970895399983721513455827591658972849762992511397630901680697640222816620581024011846081747552344966372990121912125485292131) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_62962489cf34d0ec
  have hInt54 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt55 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt56 : (-26903988992594088796412640356046190125099121636335226655589858554006895290819505978340343386098273019210775177135984373661322371904579358434638584548615581 : Int) * ((585 * 2 ^ 507 : Nat) : Int) = (-26903988992594088796412640356046190125099121636335226655589858554006895290819505978340343386098273019210775177135984373661322371904579358434638584548615581 : Int) * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanH0) - (((-q11EdgeS002G018082P07AtanDown) * q11EdgeS002G018082P07AtanP6) / (13 : Rat))) = q11EdgeS002G018082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt59 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt60 : (-26903988992357823630722593717742970895399983721513455827591658972849762992511397630901680697640222816620581024011846081747552344966372990121912125485292131 : Int) * ((585 * 2 ^ 507 : Nat) : Int) = (-26903988992357823630722593717742970895399983721513455827591658972849762992511397630901680697640222816620581024011846081747552344966372990121912125485292131 : Int) * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G018082P07AtanDown * q11EdgeS002G018082P07AtanH0) + (((-q11EdgeS002G018082P07AtanDown) * q11EdgeS002G018082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G018082P07AtanUp - q11EdgeS002G018082P07AtanDown)) = q11EdgeS002G018082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f80c90f70c85f03e : q11EdgeS002G018082P07AtanShifted.lo = N3.frac (3160771926010745074412996292063952924914639867998134901829309124192328952553358492846178353054027364808176849707739447307567296423144337114795786658142302792195143290611) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b70437644f4d3cc7 : q11EdgeS002G018082P07AtanShifted.hi = N3.frac (3160771926033277076497754060288835569201016172988776693843828233343457881804183045642040520966283058618593327116231125401352278794774983300390997248851535738940680122637) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P07AtanShifted_exact : atanS q11EdgeS002G018082P07AtanReduced = q11EdgeS002G018082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G018082P07AtanReduced q11EdgeS002G018082P07AtanRatio q11EdgeS002G018082P07AtanIndex q11EdgeS002G018082P07AtanSeries q11EdgeS002G018082P07AtanShifted
    q11EdgeS002G018082P07AtanIndex_exact q11EdgeS002G018082P07AtanRatio_exact q11EdgeS002G018082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G018082P07AtanSeries.lo = N3.frac (-26903988992594088796412640356046190125099121636335226655589858554006895290819505978340343386098273019210775177135984373661322371904579358434638584548615581) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_835752d624d29c77
  have hBridge9 : q11EdgeS002G018082P07AtanSeries.hi = N3.frac (-26903988992357823630722593717742970895399983721513455827591658972849762992511397630901680697640222816620581024011846081747552344966372990121912125485292131) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_62962489cf34d0ec
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt12 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt13 : ((244978663126864154172 : Int) * ((585 * 2 ^ 507 : Nat) : Int) + (-26903988992594088796412640356046190125099121636335226655589858554006895290819505978340343386098273019210775177135984373661322371904579358434638584548615581 : Int) * 1000000000000000000000) * (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) = (3160771926010745074412996292063952924914639867998134901829309124192328952553358492846178353054027364808176849707739447307567296423144337114795786658142302792195143290611 : Int) * 1000000000000000000000 * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G018082P07AtanSeries.lo) = N3.frac (3160771926010745074412996292063952924914639867998134901829309124192328952553358492846178353054027364808176849707739447307567296423144337114795786658142302792195143290611) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt17 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt18 : ((244978663126864154174 : Int) * ((585 * 2 ^ 507 : Nat) : Int) + (-26903988992357823630722593717742970895399983721513455827591658972849762992511397630901680697640222816620581024011846081747552344966372990121912125485292131 : Int) * 1000000000000000000000) * (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) = (3160771926033277076497754060288835569201016172988776693843828233343457881804183045642040520966283058618593327116231125401352278794774983300390997248851535738940680122637 : Int) * 1000000000000000000000 * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G018082P07AtanSeries.hi) = N3.frac (3160771926033277076497754060288835569201016172988776693843828233343457881804183045642040520966283058618593327116231125401352278794774983300390997248851535738940680122637) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G018082P07AtanShifted.lo = N3.frac (3160771926010745074412996292063952924914639867998134901829309124192328952553358492846178353054027364808176849707739447307567296423144337114795786658142302792195143290611) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f80c90f70c85f03e
  have hBridge21 : q11EdgeS002G018082P07AtanShifted.hi = N3.frac (3160771926033277076497754060288835569201016172988776693843828233343457881804183045642040520966283058618593327116231125401352278794774983300390997248851535738940680122637) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b70437644f4d3cc7
  have hInt22 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt23 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt24 : (3160771926010745074412996292063952924914639867998134901829309124192328952553358492846178353054027364808176849707739447307567296423144337114795786658142302792195143290611 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) = (3160771926010745074412996292063952924914639867998134901829309124192328952553358492846178353054027364808176849707739447307567296423144337114795786658142302792195143290611 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G018082P07AtanSeries.lo) = q11EdgeS002G018082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt27 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt28 : (3160771926033277076497754060288835569201016172988776693843828233343457881804183045642040520966283058618593327116231125401352278794774983300390997248851535738940680122637 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) = (3160771926033277076497754060288835569201016172988776693843828233343457881804183045642040520966283058618593327116231125401352278794774983300390997248851535738940680122637 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G018082P07AtanSeries.hi) = q11EdgeS002G018082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G018082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_68d669a90084b02b : q11EdgeS002G018082P07AtanPositive.lo = N3.frac (33557618170196964860477452393688117646050849463951802898992677332226716939029417129074829196242598827235640175949561752049929325462359147253180069833723393465802813263603) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fddb7c1737d602aa : q11EdgeS002G018082P07AtanPositive.hi = N3.frac (33557618170219496862679088427636831039480152769225900837494423955839222388168408518439065282056266545863360913856750569543938228135175257399980852633865179814415854285069) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P07AtanPositive_exact : atanP q11EdgeS002G018082P07AtanMagnitude = q11EdgeS002G018082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G018082P07AtanMagnitude q11EdgeS002G018082P07AtanReduced q11EdgeS002G018082P07AtanShifted q11EdgeS002G018082P07AtanPositive
    q11EdgeS002G018082P07AtanReduced_exact q11EdgeS002G018082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P07AtanMagnitude = N3.frac (12442323287856437587) (1692735260156250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1692735260156250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1692735260156249999 rfl
  have hInt7 : (1 : Int) * 1692735260156250000 < (12442323287856437587 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10749588027700187586 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G018082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G018082P07AtanShifted.lo = N3.frac (3160771926010745074412996292063952924914639867998134901829309124192328952553358492846178353054027364808176849707739447307567296423144337114795786658142302792195143290611) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f80c90f70c85f03e
  have hBridge24 : q11EdgeS002G018082P07AtanShifted.hi = N3.frac (3160771926033277076497754060288835569201016172988776693843828233343457881804183045642040520966283058618593327116231125401352278794774983300390997248851535738940680122637) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b70437644f4d3cc7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt32 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt33 : ((157079632679489661923 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) - (3160771926033277076497754060288835569201016172988776693843828233343457881804183045642040520966283058618593327116231125401352278794774983300390997248851535738940680122637 : Int) * 100000000000000000000) * (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) = (33557618170196964860477452393688117646050849463951802898992677332226716939029417129074829196242598827235640175949561752049929325462359147253180069833723393465802813263603 : Int) * 100000000000000000000 * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082P07AtanShifted.hi) = N3.frac (33557618170196964860477452393688117646050849463951802898992677332226716939029417129074829196242598827235640175949561752049929325462359147253180069833723393465802813263603) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt42 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt43 : ((314159265358979323847 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) - (3160771926010745074412996292063952924914639867998134901829309124192328952553358492846178353054027364808176849707739447307567296423144337114795786658142302792195143290611 : Int) * 200000000000000000000) * (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) = (33557618170219496862679088427636831039480152769225900837494423955839222388168408518439065282056266545863360913856750569543938228135175257399980852633865179814415854285069 : Int) * 200000000000000000000 * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082P07AtanShifted.lo) = N3.frac (33557618170219496862679088427636831039480152769225900837494423955839222388168408518439065282056266545863360913856750569543938228135175257399980852633865179814415854285069) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G018082P07AtanPositive.lo = N3.frac (33557618170196964860477452393688117646050849463951802898992677332226716939029417129074829196242598827235640175949561752049929325462359147253180069833723393465802813263603) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_68d669a90084b02b
  have hBridge46 : q11EdgeS002G018082P07AtanPositive.hi = N3.frac (33557618170219496862679088427636831039480152769225900837494423955839222388168408518439065282056266545863360913856750569543938228135175257399980852633865179814415854285069) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fddb7c1737d602aa
  have hInt47 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt48 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt49 : (33557618170196964860477452393688117646050849463951802898992677332226716939029417129074829196242598827235640175949561752049929325462359147253180069833723393465802813263603 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) = (33557618170196964860477452393688117646050849463951802898992677332226716939029417129074829196242598827235640175949561752049929325462359147253180069833723393465802813263603 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082P07AtanShifted.hi) = q11EdgeS002G018082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt52 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt53 : (33557618170219496862679088427636831039480152769225900837494423955839222388168408518439065282056266545863360913856750569543938228135175257399980852633865179814415854285069 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) = (33557618170219496862679088427636831039480152769225900837494423955839222388168408518439065282056266545863360913856750569543938228135175257399980852633865179814415854285069 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082P07AtanShifted.lo) = q11EdgeS002G018082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G018082P07AtanValue_exact : atanI q11EdgeS002G018082P07AtanArgument = q11EdgeS002G018082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G018082P07AtanArgument q11EdgeS002G018082P07AtanMagnitude q11EdgeS002G018082P07AtanPositive q11EdgeS002G018082P07AtanValue
    q11EdgeS002G018082P07AtanMagnitude_exact q11EdgeS002G018082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P07AtanArgument = N3.frac (12442323287856437587) (1692735260156250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1692735260156250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1692735260156249999 rfl
  have hInt7 : (0 : Int) * 1692735260156250000 ≤ (12442323287856437587 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12442323287856437587 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G018082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082P07AtanPositive.lo = N3.frac (33557618170196964860477452393688117646050849463951802898992677332226716939029417129074829196242598827235640175949561752049929325462359147253180069833723393465802813263603) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_68d669a90084b02b
  have hBridge10 : q11EdgeS002G018082P07AtanPositive.hi = N3.frac (33557618170219496862679088427636831039480152769225900837494423955839222388168408518439065282056266545863360913856750569543938228135175257399980852633865179814415854285069) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fddb7c1737d602aa
  have hInt11 : 0 < ((55789947509765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt12 : (1578436809876 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) ≤ (33557618170196964860477452393688117646050849463951802898992677332226716939029417129074829196242598827235640175949561752049929325462359147253180069833723393465802813263603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6170702814853310616636300870050610931621745487568405332377459302961547439266413744510865691144780125794321280590373206500080247716351053370808626627373402104297504636928 rfl
  have hInt13 : (33557618170196964860477452393688117646050849463951802898992677332226716939029417129074829196242598827235640175949561752049929325462359147253180069833723393465802813263603 : Int) * 1099511627776 < ((1578436809876 : Int)+1) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17204950329912839211949099186640618365823757404706898645255908010713236141015991218949986408594647754250462779646719585741034194170159627002692211260626597895702495363071 rfl
  have hBridge14 : (rdn q11EdgeS002G018082P07AtanPositive.lo) = N3.frac (1578436809876) 1099511627776 := root129_rdn_cert (1578436809876 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((55789947509765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt16 : ((1578436809878 : Int)-1) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) < (33557618170219496862679088427636831039480152769225900837494423955839222388168408518439065282056266545863360913856750569543938228135175257399980852633865179814415854285069 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7569248087860412245297560923705361593716712807394474102041955841769164049703041252794628328554937738834581555375594119882564219255279388372226580499313535557840922476543 rfl
  have hInt17 : (33557618170219496862679088427636831039480152769225900837494423955839222388168408518439065282056266545863360913856750569543938228135175257399980852633865179814415854285069 : Int) * 1099511627776 ≤ (1578436809878 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15806405056905737583287839132985867703728790084880829875591411471905619530579363710666223771184490141210202504861498672358550222631231292001274257388686464442159077523456 rfl
  have hBridge18 : (rup q11EdgeS002G018082P07AtanPositive.hi) = N3.frac (1578436809878) 1099511627776 := root129_rup_cert (1578436809878 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G018082P07AtanValue.lo = N3.frac (394609202469) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G018082P07AtanValue.hi = N3.frac (789218404939) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1578436809876 : Int) * 274877906944 = (394609202469 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G018082P07AtanPositive.lo) = q11EdgeS002G018082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1578436809878 : Int) * 549755813888 = (789218404939 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G018082P07AtanPositive.hi) = q11EdgeS002G018082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G018082P07 : EV := ⟨⟨((-778634675723 : Rat) / 1099511627776), ((-778634675721 : Rat) / 1099511627776)⟩, ⟨((270141182167 : Rat) / 1099511627776), ((33767647771 : Rat) / 137438953472)⟩, ⟨((394609202469 : Rat) / 274877906944), ((789218404939 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G018082P07AtU_exact : edge q11EdgeS002G018082P07U q11EdgeS002G018082Y = q11EdgeS002G018082P07 := by
  refine q11Edge082_exact q11EdgeS002G018082P07U q11EdgeS002G018082Y q11EdgeS002G018082P07LogArgument q11EdgeS002G018082P07AtanArgument q11EdgeS002G018082P07LogValue q11EdgeS002G018082P07AtanValue q11EdgeS002G018082P07
    q11EdgeS002G018082P07LogArgument_exact q11EdgeS002G018082P07AtanArgument_exact q11EdgeS002G018082P07LogValue_exact q11EdgeS002G018082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P07U = N3.frac (12442323287856437587) (9821575899579330625) := rfl
  have hBridge5 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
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
  have hInt17 : 0 < (9821575899579330625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9821575899579330624 rfl
  have hInt18 : (0 : Int) * 9821575899579330625 ≤ (12442323287856437587 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12442323287856437587 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G018082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15714521439326929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15714521439326928 rfl
  have hInt22 : (0 : Int) * 15714521439326929 ≤ (2708376416250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2708376416250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G018082P07LogValue.lo = N3.frac (270141182167) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G018082P07LogValue.hi = N3.frac (33767647771) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (270141182167 : Int) * (1099511627776 : Int) = (270141182167 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P07LogValue.lo) = N3.frac (270141182167) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (33767647771 : Int) * (137438953472 : Int) = (33767647771 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P07LogValue.hi) = N3.frac (33767647771) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G018082P07AtanValue.lo = N3.frac (394609202469) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G018082P07AtanValue.hi = N3.frac (789218404939) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((270141182167 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-829370445609 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P07LogValue.lo) - (1 : Rat)) = N3.frac (-829370445609) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9821575899579330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10798936904672001329138237440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12442323287856437587 : Int) * (-829370445609 : Int) * (10798936904672001329138237440000 : Int) = (-10319295209660731619949486705483 : Int) * 9821575899579330625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P07LogValue.lo) - (1 : Rat))) = N3.frac (-10319295209660731619949486705483) (10798936904672001329138237440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (269973422616800033228455936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2708376416250000 : Int) * (394609202469 : Int) * (269973422616800033228455936 : Int) = (66796891100141304482578125 : Int) * 15714521439326929 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G018082Y * q11EdgeS002G018082P07AtanValue.lo) = N3.frac (66796891100141304482578125) (269973422616800033228455936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10798936904672001329138237440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (269973422616800033228455936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10798936904672001329138237440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10319295209660731619949486705483 : Int) * 269973422616800033228455936 + (66796891100141304482578125 : Int) * 10798936904672001329138237440000) * (10798936904672001329138237440000 : Int) = (-7647419565655079440646361705483 : Int) * 10798936904672001329138237440000 * 269973422616800033228455936 := rfl
  have hBridge57 : ((q11EdgeS002G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P07AtanValue.lo)) = N3.frac (-7647419565655079440646361705483) (10798936904672001329138237440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((33767647771 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-103671305701 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P07LogValue.hi) - (1 : Rat)) = N3.frac (-103671305701) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9821575899579330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1349867113084000166142279680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12442323287856437587 : Int) * (-103671305701 : Int) * (1349867113084000166142279680000 : Int) = (-1289911901206036162082703783487 : Int) * 9821575899579330625 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS002G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1289911901206036162082703783487) (1349867113084000166142279680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (539946845233600066456911872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2708376416250000 : Int) * (789218404939 : Int) * (539946845233600066456911872 : Int) = (133593782200451882491171875 : Int) * 15714521439326929 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G018082Y * q11EdgeS002G018082P07AtanValue.hi) = N3.frac (133593782200451882491171875) (539946845233600066456911872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1349867113084000166142279680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (539946845233600066456911872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1349867113084000166142279680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1289911901206036162082703783487 : Int) * 539946845233600066456911872 + (133593782200451882491171875 : Int) * 1349867113084000166142279680000) * (1349867113084000166142279680000 : Int) = (-955927445704906455854774095987 : Int) * 1349867113084000166142279680000 * 539946845233600066456911872 := rfl
  have hBridge77 : ((q11EdgeS002G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P07AtanValue.hi)) = N3.frac (-955927445704906455854774095987) (1349867113084000166142279680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10798936904672001329138237440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-778634675723 : Int) * 10798936904672001329138237440000 ≤ (-7647419565655079440646361705483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2973819043303763766492834824192 rfl
  have hInt80 : (-7647419565655079440646361705483 : Int) * 1099511627776 < ((-778634675723 : Int)+1) * 10798936904672001329138237440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7825117861368237562645402615807 rfl
  have hBridge81 : (rdn ((q11EdgeS002G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P07AtanValue.lo))) = N3.frac (-778634675723) 1099511627776 := root129_rdn_cert (-778634675723 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1349867113084000166142279680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-778634675721 : Int)-1) * 1349867113084000166142279680000 < (-955927445704906455854774095987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197215684094310611204689625087 rfl
  have hInt84 : (-955927445704906455854774095987 : Int) * 1099511627776 ≤ (-778634675721 : Int) * 1349867113084000166142279680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152651428989689554937590054912 rfl
  have hBridge85 : (rup ((q11EdgeS002G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P07AtanValue.hi))) = N3.frac (-778634675721) 1099511627776 := root129_rup_cert (-778634675721 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G018082P07.g.lo = N3.frac (-778634675723) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-778634675723 : Int) * 1099511627776 = (-778634675723 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P07AtanValue.lo))) = q11EdgeS002G018082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G018082P07.g.hi = N3.frac (-778634675721) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-778634675721 : Int) * 1099511627776 = (-778634675721 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P07AtanValue.hi))) = q11EdgeS002G018082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G018082P07.l.lo = N3.frac (270141182167) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (270141182167 : Int) * 1099511627776 = (270141182167 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P07LogValue.lo) = q11EdgeS002G018082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G018082P07.l.hi = N3.frac (33767647771) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (33767647771 : Int) * 137438953472 = (33767647771 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P07LogValue.hi) = q11EdgeS002G018082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G018082P07.a.lo = N3.frac (394609202469) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (394609202469 : Int) * 274877906944 = (394609202469 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G018082P07AtanValue.lo = q11EdgeS002G018082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G018082P07.a.hi = N3.frac (789218404939) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (789218404939 : Int) * 549755813888 = (789218404939 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G018082P07AtanValue.hi = q11EdgeS002G018082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G018082P07_exact : edge (q11EdgeS002G018082X - pinnedEdge 7) q11EdgeS002G018082Y = q11EdgeS002G018082P07 := by
  rw [q11EdgeS002G018082P07U_exact]
  exact q11EdgeS002G018082P07AtU_exact

end Li2Lean.P0.Q11Data
end
