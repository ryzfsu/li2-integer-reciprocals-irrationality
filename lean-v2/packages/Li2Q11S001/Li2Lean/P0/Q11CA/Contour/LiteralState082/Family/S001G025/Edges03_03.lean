/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G025.Coordinates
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
def q11EdgeS001G025082P03U : Rat := ((556075068671394844551 : Rat) / 313290030093659901250)
def q11EdgeS001G025082P03LogArgument : Rat := ((310514168502322082173216108725661454391601 : Rat) / 98150642956086326553591252102159751562500)
def q11EdgeS001G025082P03AtanArgument : Rat := ((556075068671394844551 : Rat) / 35981752381250000000)
theorem q11EdgeS001G025082P03U_exact : q11EdgeS001G025082X - pinnedEdge 3 = q11EdgeS001G025082P03U := by
  have hBridge1 : q11EdgeS001G025082X = N3.frac (3007525349919729131329) (1253160120374639605000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313290030093659901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007525349919729131329 : Int) * 32 - (20 : Int) * 1253160120374639605000) * (313290030093659901250 : Int) = (556075068671394844551 : Int) * 1253160120374639605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G025082X - pinnedEdge 3) = N3.frac (556075068671394844551) (313290030093659901250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G025082P03U = N3.frac (556075068671394844551) (313290030093659901250) := rfl
  have hInt9 : (313290030093659901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313290030093659901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (556075068671394844551 : Int) * 313290030093659901250 = (556075068671394844551 : Int) * 313290030093659901250 := rfl
  have hBridge12 : (q11EdgeS001G025082X - pinnedEdge 3) = q11EdgeS001G025082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G025082P03LogArgument_exact : q11EdgeS001G025082P03U ^ 2 + q11EdgeS001G025082Y ^ 2 = q11EdgeS001G025082P03LogArgument := by
  have hBridge1 : q11EdgeS001G025082P03U = N3.frac (556075068671394844551) (313290030093659901250) := rfl
  have hInt2 : (313290030093659901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313290030093659901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98150642956086326553591252102159751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556075068671394844551 : Int) * (556075068671394844551 : Int) * (98150642956086326553591252102159751562500 : Int) = (309219481997896492127864546225661454391601 : Int) * 313290030093659901250 * 313290030093659901250 := rfl
  have hBridge6 : (q11EdgeS001G025082P03U * q11EdgeS001G025082P03U) = N3.frac (309219481997896492127864546225661454391601) (98150642956086326553591252102159751562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P03U ^ 2) = (q11EdgeS001G025082P03U * q11EdgeS001G025082P03U) := pow_two q11EdgeS001G025082P03U
  have hBridge8 : (q11EdgeS001G025082P03U ^ 2) = N3.frac (309219481997896492127864546225661454391601) (98150642956086326553591252102159751562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
  have hInt10 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62816411491895248994298401345382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28785401905000000 : Int) * (28785401905000000 : Int) * (62816411491895248994298401345382241 : Int) = (828599362832377629025000000000000 : Int) * 250632024074927921 * 250632024074927921 := rfl
  have hBridge14 : (q11EdgeS001G025082Y * q11EdgeS001G025082Y) = N3.frac (828599362832377629025000000000000) (62816411491895248994298401345382241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G025082Y ^ 2) = (q11EdgeS001G025082Y * q11EdgeS001G025082Y) := pow_two q11EdgeS001G025082Y
  have hBridge16 : (q11EdgeS001G025082Y ^ 2) = N3.frac (828599362832377629025000000000000) (62816411491895248994298401345382241) := hBridge15.trans hBridge14
  have hInt17 : (98150642956086326553591252102159751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62816411491895248994298401345382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98150642956086326553591252102159751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((309219481997896492127864546225661454391601 : Int) * 62816411491895248994298401345382241 + (828599362832377629025000000000000 : Int) * 98150642956086326553591252102159751562500) * (98150642956086326553591252102159751562500 : Int) = (310514168502322082173216108725661454391601 : Int) * 98150642956086326553591252102159751562500 * 62816411491895248994298401345382241 := rfl
  have hBridge21 : ((q11EdgeS001G025082P03U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = N3.frac (310514168502322082173216108725661454391601) (98150642956086326553591252102159751562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G025082P03LogArgument = N3.frac (310514168502322082173216108725661454391601) (98150642956086326553591252102159751562500) := rfl
  have hInt23 : (98150642956086326553591252102159751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98150642956086326553591252102159751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (310514168502322082173216108725661454391601 : Int) * 98150642956086326553591252102159751562500 = (310514168502322082173216108725661454391601 : Int) * 98150642956086326553591252102159751562500 := rfl
  have hBridge26 : ((q11EdgeS001G025082P03U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = q11EdgeS001G025082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G025082P03AtanArgument_exact : q11EdgeS001G025082P03U / q11EdgeS001G025082Y = q11EdgeS001G025082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G025082P03U = N3.frac (556075068671394844551) (313290030093659901250) := rfl
  have hBridge2 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
  have hInt3 : (313290030093659901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35981752381250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28785401905000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (556075068671394844551 : Int) * 250632024074927921 * (35981752381250000000 : Int) = (556075068671394844551 : Int) * 313290030093659901250 * (28785401905000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G025082P03U / q11EdgeS001G025082Y) = N3.frac (556075068671394844551) (35981752381250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G025082P03AtanArgument = N3.frac (556075068671394844551) (35981752381250000000) := rfl
  have hInt10 : (35981752381250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (35981752381250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (556075068671394844551 : Int) * 35981752381250000000 = (556075068671394844551 : Int) * 35981752381250000000 := rfl
  have hBridge13 : (q11EdgeS001G025082P03U / q11EdgeS001G025082Y) = q11EdgeS001G025082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G025082P03LogK : Int := 2
def q11EdgeS001G025082P03LogDown : Rat := ((434808586799 : Rat) / 549755813888)
def q11EdgeS001G025082P03LogUp : Rat := ((869617173599 : Rat) / 1099511627776)
def q11EdgeS001G025082P03LogY : Rat := ((-114947227089 : Rat) / 984564400687)
theorem q11EdgeS001G025082P03LogK_exact : logRed q11EdgeS001G025082P03LogArgument = q11EdgeS001G025082P03LogK := by
  have hBridge1 : q11EdgeS001G025082P03LogArgument = N3.frac (310514168502322082173216108725661454391601) (98150642956086326553591252102159751562500) := rfl
  have hInt2 : (98150642956086326553591252102159751562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-21653478431520064318719514858213042019099 : Int) * 310514168502322082173216108725661454391601 + (68504002091506221684825513424206119401227 : Int) * 98150642956086326553591252102159751562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G025082P03LogArgument.num = (310514168502322082173216108725661454391601 : Int) ∧ q11EdgeS001G025082P03LogArgument.den = (98150642956086326553591252102159751562500 : Nat) := N3.canonical hInt2 (-21653478431520064318719514858213042019099) (68504002091506221684825513424206119401227) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 310514168502322082173216108725661454391601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (310514168502322082173216108725661454391601 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 310514168502322082173216108725661454391601 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98150642956086326553591252102159751562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98150642956086326553591252102159751562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98150642956086326553591252102159751562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (98150642956086326553591252102159751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (196301285912172653107182504204319503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (310514168502322082173216108725661454391601 : Int) * 1 * (196301285912172653107182504204319503125000 : Int) = (310514168502322082173216108725661454391601 : Int) * 98150642956086326553591252102159751562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G025082P03LogArgument / pow2z (1 : Int)) = N3.frac (310514168502322082173216108725661454391601) (196301285912172653107182504204319503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (196301285912172653107182504204319503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196301285912172653107182504204319503124999 rfl
  have hInt41 : (4 : Int) * 196301285912172653107182504204319503125000 < (310514168502322082173216108725661454391601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146337361858275634090918309359706350674802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G025082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G025082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G025082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 310514168502322082173216108725661454391601 : Int) - (Nat.log2 98150642956086326553591252102159751562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G025082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G025082P03LogDown_exact : rdn (q11EdgeS001G025082P03LogArgument / pow2z q11EdgeS001G025082P03LogK) = q11EdgeS001G025082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G025082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G025082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G025082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P03LogArgument = N3.frac (310514168502322082173216108725661454391601) (98150642956086326553591252102159751562500) := rfl
  have hInt10 : (98150642956086326553591252102159751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (392602571824345306214365008408639006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310514168502322082173216108725661454391601 : Int) * 1 * (392602571824345306214365008408639006250000 : Int) = (310514168502322082173216108725661454391601 : Int) * 98150642956086326553591252102159751562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P03LogArgument / pow2z q11EdgeS001G025082P03LogK) = N3.frac (310514168502322082173216108725661454391601) (392602571824345306214365008408639006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (392602571824345306214365008408639006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (869617173598 : Int) * 392602571824345306214365008408639006250000 ≤ (310514168502322082173216108725661454391601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 306344889188551575344466319388342265209376 rfl
  have hInt18 : (310514168502322082173216108725661454391601 : Int) * 1099511627776 < ((869617173598 : Int)+1) * 392602571824345306214365008408639006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86257682635793730869898689020296741040623 rfl
  have hBridge19 : (rdn (q11EdgeS001G025082P03LogArgument / pow2z q11EdgeS001G025082P03LogK)) = N3.frac (869617173598) 1099511627776 := root129_rdn_cert (869617173598 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G025082P03LogDown = N3.frac (434808586799) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (869617173598 : Int) * 549755813888 = (434808586799 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G025082P03LogArgument / pow2z q11EdgeS001G025082P03LogK)) = q11EdgeS001G025082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G025082P03LogUp_exact : rup (q11EdgeS001G025082P03LogArgument / pow2z q11EdgeS001G025082P03LogK) = q11EdgeS001G025082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G025082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G025082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G025082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P03LogArgument = N3.frac (310514168502322082173216108725661454391601) (98150642956086326553591252102159751562500) := rfl
  have hInt10 : (98150642956086326553591252102159751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (392602571824345306214365008408639006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310514168502322082173216108725661454391601 : Int) * 1 * (392602571824345306214365008408639006250000 : Int) = (310514168502322082173216108725661454391601 : Int) * 98150642956086326553591252102159751562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P03LogArgument / pow2z q11EdgeS001G025082P03LogK) = N3.frac (310514168502322082173216108725661454391601) (392602571824345306214365008408639006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (392602571824345306214365008408639006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((869617173599 : Int)-1) * 392602571824345306214365008408639006250000 < (310514168502322082173216108725661454391601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306344889188551575344466319388342265209375 rfl
  have hInt18 : (310514168502322082173216108725661454391601 : Int) * 1099511627776 ≤ (869617173599 : Int) * 392602571824345306214365008408639006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86257682635793730869898689020296741040624 rfl
  have hBridge19 : (rup (q11EdgeS001G025082P03LogArgument / pow2z q11EdgeS001G025082P03LogK)) = N3.frac (869617173599) 1099511627776 := root129_rup_cert (869617173599 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G025082P03LogUp = N3.frac (869617173599) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (869617173599 : Int) * 1099511627776 = (869617173599 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G025082P03LogArgument / pow2z q11EdgeS001G025082P03LogK)) = q11EdgeS001G025082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G025082P03LogY_exact : logCoordinate q11EdgeS001G025082P03LogDown = q11EdgeS001G025082P03LogY := by
  have hBridge1 : q11EdgeS001G025082P03LogDown = N3.frac (434808586799) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((434808586799 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-114947227089 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G025082P03LogDown - (1 : Rat)) = N3.frac (-114947227089) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((434808586799 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (984564400687 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G025082P03LogDown + (1 : Rat)) = N3.frac (984564400687) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-114947227089 : Int) * 549755813888 * (984564400687 : Int) = (-114947227089 : Int) * 549755813888 * (984564400687 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G025082P03LogDown - (1 : Rat)) / (q11EdgeS001G025082P03LogDown + (1 : Rat))) = N3.frac (-114947227089) (984564400687) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G025082P03LogDown = ((q11EdgeS001G025082P03LogDown - (1 : Rat)) / (q11EdgeS001G025082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G025082P03LogDown = N3.frac (-114947227089) (984564400687) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G025082P03LogY = N3.frac (-114947227089) (984564400687) := rfl
  have hInt23 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-114947227089 : Int) * 984564400687 = (-114947227089 : Int) * 984564400687 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G025082P03LogDown = q11EdgeS001G025082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G025082P03LogH0 : Rat := ((47292136366449540947935727299228529347469128938062397520872352210851828470468241331994275952003497711129319567301349190164 : Rat) / 47076479421043040705268371065073205996646928971297553917274077247944441163191974133711129384631624884883035307491591196695)
def q11EdgeS001G025082P03LogH1 : Rat := ((48965219538910104322835145976960649561287768924863379743839524128582320999771639985931136404943767 : Rat) / 145692425730074049452002498947301635901415466338222869053029439813152811733479412783547449084060965)
def q11EdgeS001G025082P03LogH2 : Rat := ((10118361370185573231306087244165956579873227667520347310236869037819710624 : Rat) / 50098815979063728716944321750673869975036924213551161880279914352845041495)
def q11EdgeS001G025082P03LogH3 : Rat := ((1492457150777430368391606843371343222013935723665 : Rat) / 10336397447953242424287742662908423806567522906571)
def q11EdgeS001G025082P03LogH4 : Rat := ((10781953435240717565516948 : Rat) / 95967338850914997121124931)
def q11EdgeS001G025082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082P03LogP1 : Rat := ((13212865015450135413921 : Rat) / 969367059100151486071969)
def q11EdgeS001G025082P03LogP2 : Rat := ((174579801916506107150421271638495830000594241 : Rat) / 939672495268476584026158423900765800597047536961)
def q11EdgeS001G025082P03LogP3 : Rat := ((2306699357146818045599575228168372536356756574434528553348503828961 : Rat) / 910887563255704158489896759103161272273398622064566579641452988233546209)
def q11EdgeS001G025082P03LogP4 : Rat := ((30478107237206509443193889781650569063068352891551102972515131901148362801030413122366081 : Rat) / 882984398364085148193954539074555369099487674777108297291087514019107949899875228991196661115521)
def q11EdgeS001G025082P03LogP5 : Rat := ((402703116851623470368992254017704469741378499690239127733361745815050833563021481440181009643702100893825613601 : Rat) / 855935989473509831004879473910421927211762344932682798495892313598989839330763166067475079720574997906964278318028930849)
def q11EdgeS001G025082P03LogP6 : Rat := ((5320861924261543631782629255091905385720888253179636138591447419664734599204719426291986231376139601959160217376220565666477942339521 : Rat) / 829716152893914444617040254711179514620995292269439268561208832052620914350812132941639789927042427310699282918444595620843993252788815738271681)
theorem q11EdgeS001G025082P03LogH6_exact : hsum (q11EdgeS001G025082P03LogY ^ 2) 6 0 = q11EdgeS001G025082P03LogH6 := by
  have hBridge1 : q11EdgeS001G025082P03LogY = N3.frac (-114947227089) (984564400687) := rfl
  have hInt2 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114947227089 : Int) * (-114947227089 : Int) * (969367059100151486071969 : Int) = (13212865015450135413921 : Int) * 984564400687 * 984564400687 := rfl
  have hBridge6 : (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogY) = N3.frac (13212865015450135413921) (969367059100151486071969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P03LogY ^ 2) = (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogY) := pow_two q11EdgeS001G025082P03LogY
  have hBridge8 : (q11EdgeS001G025082P03LogY ^ 2) = N3.frac (13212865015450135413921) (969367059100151486071969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G025082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G025082P03LogH5_exact : hsum (q11EdgeS001G025082P03LogY ^ 2) 5 1 = q11EdgeS001G025082P03LogH5 := by
  have hBridge1 : q11EdgeS001G025082P03LogY = N3.frac (-114947227089) (984564400687) := rfl
  have hInt2 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114947227089 : Int) * (-114947227089 : Int) * (969367059100151486071969 : Int) = (13212865015450135413921 : Int) * 984564400687 * 984564400687 := rfl
  have hBridge6 : (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogY) = N3.frac (13212865015450135413921) (969367059100151486071969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P03LogY ^ 2) = (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogY) := pow_two q11EdgeS001G025082P03LogY
  have hBridge8 : (q11EdgeS001G025082P03LogY ^ 2) = N3.frac (13212865015450135413921) (969367059100151486071969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13212865015450135413921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 969367059100151486071969 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G025082P03LogY ^ 2) * q11EdgeS001G025082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082P03LogY ^ 2) * q11EdgeS001G025082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082P03LogY ^ 2) * q11EdgeS001G025082P03LogH6)) = q11EdgeS001G025082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P03LogY ^ 2) 5 0 q11EdgeS001G025082P03LogH6 q11EdgeS001G025082P03LogH5 q11EdgeS001G025082P03LogH6_exact hBridge32
theorem q11EdgeS001G025082P03LogH4_exact : hsum (q11EdgeS001G025082P03LogY ^ 2) 4 2 = q11EdgeS001G025082P03LogH4 := by
  have hBridge1 : q11EdgeS001G025082P03LogY = N3.frac (-114947227089) (984564400687) := rfl
  have hInt2 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114947227089 : Int) * (-114947227089 : Int) * (969367059100151486071969 : Int) = (13212865015450135413921 : Int) * 984564400687 * 984564400687 := rfl
  have hBridge6 : (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogY) = N3.frac (13212865015450135413921) (969367059100151486071969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P03LogY ^ 2) = (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogY) := pow_two q11EdgeS001G025082P03LogY
  have hBridge8 : (q11EdgeS001G025082P03LogY ^ 2) = N3.frac (13212865015450135413921) (969367059100151486071969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P03LogH4 = N3.frac (10781953435240717565516948) (95967338850914997121124931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10663037650101666346791659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13212865015450135413921 : Int) * (1 : Int) * (10663037650101666346791659 : Int) = (13212865015450135413921 : Int) * 969367059100151486071969 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G025082P03LogY ^ 2) * q11EdgeS001G025082P03LogH5) = N3.frac (13212865015450135413921) (10663037650101666346791659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10663037650101666346791659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95967338850914997121124931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10663037650101666346791659 + (13212865015450135413921 : Int) * 9) * (95967338850914997121124931 : Int) = (10781953435240717565516948 : Int) * 9 * 10663037650101666346791659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082P03LogY ^ 2) * q11EdgeS001G025082P03LogH5)) = N3.frac (10781953435240717565516948) (95967338850914997121124931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95967338850914997121124931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95967338850914997121124931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10781953435240717565516948 : Int) * 95967338850914997121124931 = (10781953435240717565516948 : Int) * 95967338850914997121124931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082P03LogY ^ 2) * q11EdgeS001G025082P03LogH5)) = q11EdgeS001G025082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P03LogY ^ 2) 4 1 q11EdgeS001G025082P03LogH5 q11EdgeS001G025082P03LogH4 q11EdgeS001G025082P03LogH5_exact hBridge32
theorem q11EdgeS001G025082P03LogH3_exact : hsum (q11EdgeS001G025082P03LogY ^ 2) 3 3 = q11EdgeS001G025082P03LogH3 := by
  have hBridge1 : q11EdgeS001G025082P03LogY = N3.frac (-114947227089) (984564400687) := rfl
  have hInt2 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114947227089 : Int) * (-114947227089 : Int) * (969367059100151486071969 : Int) = (13212865015450135413921 : Int) * 984564400687 * 984564400687 := rfl
  have hBridge6 : (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogY) = N3.frac (13212865015450135413921) (969367059100151486071969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P03LogY ^ 2) = (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogY) := pow_two q11EdgeS001G025082P03LogY
  have hBridge8 : (q11EdgeS001G025082P03LogY ^ 2) = N3.frac (13212865015450135413921) (969367059100151486071969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P03LogH3 = N3.frac (1492457150777430368391606843371343222013935723665) (10336397447953242424287742662908423806567522906571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P03LogH4 = N3.frac (10781953435240717565516948) (95967338850914997121124931) := rfl
  have hInt19 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95967338850914997121124931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10336397447953242424287742662908423806567522906571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13212865015450135413921 : Int) * (10781953435240717565516948 : Int) * (10336397447953242424287742662908423806567522906571 : Int) = (15828943926967164921929320098711249647146737012 : Int) * 969367059100151486071969 * 95967338850914997121124931 := rfl
  have hBridge23 : ((q11EdgeS001G025082P03LogY ^ 2) * q11EdgeS001G025082P03LogH4) = N3.frac (15828943926967164921929320098711249647146737012) (10336397447953242424287742662908423806567522906571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10336397447953242424287742662908423806567522906571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10336397447953242424287742662908423806567522906571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10336397447953242424287742662908423806567522906571 + (15828943926967164921929320098711249647146737012 : Int) * 7) * (10336397447953242424287742662908423806567522906571 : Int) = (1492457150777430368391606843371343222013935723665 : Int) * 7 * 10336397447953242424287742662908423806567522906571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082P03LogY ^ 2) * q11EdgeS001G025082P03LogH4)) = N3.frac (1492457150777430368391606843371343222013935723665) (10336397447953242424287742662908423806567522906571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10336397447953242424287742662908423806567522906571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10336397447953242424287742662908423806567522906571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1492457150777430368391606843371343222013935723665 : Int) * 10336397447953242424287742662908423806567522906571 = (1492457150777430368391606843371343222013935723665 : Int) * 10336397447953242424287742662908423806567522906571 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082P03LogY ^ 2) * q11EdgeS001G025082P03LogH4)) = q11EdgeS001G025082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P03LogY ^ 2) 3 2 q11EdgeS001G025082P03LogH4 q11EdgeS001G025082P03LogH3 q11EdgeS001G025082P03LogH4_exact hBridge32
theorem q11EdgeS001G025082P03LogH2_exact : hsum (q11EdgeS001G025082P03LogY ^ 2) 2 4 = q11EdgeS001G025082P03LogH2 := by
  have hBridge1 : q11EdgeS001G025082P03LogY = N3.frac (-114947227089) (984564400687) := rfl
  have hInt2 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114947227089 : Int) * (-114947227089 : Int) * (969367059100151486071969 : Int) = (13212865015450135413921 : Int) * 984564400687 * 984564400687 := rfl
  have hBridge6 : (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogY) = N3.frac (13212865015450135413921) (969367059100151486071969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P03LogY ^ 2) = (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogY) := pow_two q11EdgeS001G025082P03LogY
  have hBridge8 : (q11EdgeS001G025082P03LogY ^ 2) = N3.frac (13212865015450135413921) (969367059100151486071969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P03LogH2 = N3.frac (10118361370185573231306087244165956579873227667520347310236869037819710624) (50098815979063728716944321750673869975036924213551161880279914352845041495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P03LogH3 = N3.frac (1492457150777430368391606843371343222013935723665) (10336397447953242424287742662908423806567522906571) := rfl
  have hInt19 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10336397447953242424287742662908423806567522906571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10019763195812745743388864350134773995007384842710232376055982870569008299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13212865015450135413921 : Int) * (1492457150777430368391606843371343222013935723665 : Int) * (10019763195812745743388864350134773995007384842710232376055982870569008299 : Int) = (19719634874565497583444578806236516973168564962022986836177233450140465 : Int) * 969367059100151486071969 * 10336397447953242424287742662908423806567522906571 := rfl
  have hBridge23 : ((q11EdgeS001G025082P03LogY ^ 2) * q11EdgeS001G025082P03LogH3) = N3.frac (19719634874565497583444578806236516973168564962022986836177233450140465) (10019763195812745743388864350134773995007384842710232376055982870569008299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10019763195812745743388864350134773995007384842710232376055982870569008299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50098815979063728716944321750673869975036924213551161880279914352845041495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10019763195812745743388864350134773995007384842710232376055982870569008299 + (19719634874565497583444578806236516973168564962022986836177233450140465 : Int) * 5) * (50098815979063728716944321750673869975036924213551161880279914352845041495 : Int) = (10118361370185573231306087244165956579873227667520347310236869037819710624 : Int) * 5 * 10019763195812745743388864350134773995007384842710232376055982870569008299 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082P03LogY ^ 2) * q11EdgeS001G025082P03LogH3)) = N3.frac (10118361370185573231306087244165956579873227667520347310236869037819710624) (50098815979063728716944321750673869975036924213551161880279914352845041495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50098815979063728716944321750673869975036924213551161880279914352845041495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50098815979063728716944321750673869975036924213551161880279914352845041495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10118361370185573231306087244165956579873227667520347310236869037819710624 : Int) * 50098815979063728716944321750673869975036924213551161880279914352845041495 = (10118361370185573231306087244165956579873227667520347310236869037819710624 : Int) * 50098815979063728716944321750673869975036924213551161880279914352845041495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082P03LogY ^ 2) * q11EdgeS001G025082P03LogH3)) = q11EdgeS001G025082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P03LogY ^ 2) 2 3 q11EdgeS001G025082P03LogH3 q11EdgeS001G025082P03LogH2 q11EdgeS001G025082P03LogH3_exact hBridge32
theorem q11EdgeS001G025082P03LogH1_exact : hsum (q11EdgeS001G025082P03LogY ^ 2) 1 5 = q11EdgeS001G025082P03LogH1 := by
  have hBridge1 : q11EdgeS001G025082P03LogY = N3.frac (-114947227089) (984564400687) := rfl
  have hInt2 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114947227089 : Int) * (-114947227089 : Int) * (969367059100151486071969 : Int) = (13212865015450135413921 : Int) * 984564400687 * 984564400687 := rfl
  have hBridge6 : (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogY) = N3.frac (13212865015450135413921) (969367059100151486071969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P03LogY ^ 2) = (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogY) := pow_two q11EdgeS001G025082P03LogY
  have hBridge8 : (q11EdgeS001G025082P03LogY ^ 2) = N3.frac (13212865015450135413921) (969367059100151486071969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P03LogH1 = N3.frac (48965219538910104322835145976960649561287768924863379743839524128582320999771639985931136404943767) (145692425730074049452002498947301635901415466338222869053029439813152811733479412783547449084060965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P03LogH2 = N3.frac (10118361370185573231306087244165956579873227667520347310236869037819710624) (50098815979063728716944321750673869975036924213551161880279914352845041495) := rfl
  have hInt19 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50098815979063728716944321750673869975036924213551161880279914352845041495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48564141910024683150667499649100545300471822112740956351009813271050937244493137594515816361353655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13212865015450135413921 : Int) * (10118361370185573231306087244165956579873227667520347310236869037819710624 : Int) * (48564141910024683150667499649100545300471822112740956351009813271050937244493137594515816361353655 : Int) = (133692542961807057389215442620034753605315604040807797609903619177127918426167463805106681196704 : Int) * 969367059100151486071969 * 50098815979063728716944321750673869975036924213551161880279914352845041495 := rfl
  have hBridge23 : ((q11EdgeS001G025082P03LogY ^ 2) * q11EdgeS001G025082P03LogH2) = N3.frac (133692542961807057389215442620034753605315604040807797609903619177127918426167463805106681196704) (48564141910024683150667499649100545300471822112740956351009813271050937244493137594515816361353655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48564141910024683150667499649100545300471822112740956351009813271050937244493137594515816361353655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (145692425730074049452002498947301635901415466338222869053029439813152811733479412783547449084060965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48564141910024683150667499649100545300471822112740956351009813271050937244493137594515816361353655 + (133692542961807057389215442620034753605315604040807797609903619177127918426167463805106681196704 : Int) * 3) * (145692425730074049452002498947301635901415466338222869053029439813152811733479412783547449084060965 : Int) = (48965219538910104322835145976960649561287768924863379743839524128582320999771639985931136404943767 : Int) * 3 * 48564141910024683150667499649100545300471822112740956351009813271050937244493137594515816361353655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082P03LogY ^ 2) * q11EdgeS001G025082P03LogH2)) = N3.frac (48965219538910104322835145976960649561287768924863379743839524128582320999771639985931136404943767) (145692425730074049452002498947301635901415466338222869053029439813152811733479412783547449084060965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (145692425730074049452002498947301635901415466338222869053029439813152811733479412783547449084060965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (145692425730074049452002498947301635901415466338222869053029439813152811733479412783547449084060965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48965219538910104322835145976960649561287768924863379743839524128582320999771639985931136404943767 : Int) * 145692425730074049452002498947301635901415466338222869053029439813152811733479412783547449084060965 = (48965219538910104322835145976960649561287768924863379743839524128582320999771639985931136404943767 : Int) * 145692425730074049452002498947301635901415466338222869053029439813152811733479412783547449084060965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082P03LogY ^ 2) * q11EdgeS001G025082P03LogH2)) = q11EdgeS001G025082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P03LogY ^ 2) 1 4 q11EdgeS001G025082P03LogH2 q11EdgeS001G025082P03LogH1 q11EdgeS001G025082P03LogH2_exact hBridge32
theorem q11EdgeS001G025082P03LogH0_exact : hsum (q11EdgeS001G025082P03LogY ^ 2) 0 6 = q11EdgeS001G025082P03LogH0 := by
  have hBridge1 : q11EdgeS001G025082P03LogY = N3.frac (-114947227089) (984564400687) := rfl
  have hInt2 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114947227089 : Int) * (-114947227089 : Int) * (969367059100151486071969 : Int) = (13212865015450135413921 : Int) * 984564400687 * 984564400687 := rfl
  have hBridge6 : (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogY) = N3.frac (13212865015450135413921) (969367059100151486071969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P03LogY ^ 2) = (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogY) := pow_two q11EdgeS001G025082P03LogY
  have hBridge8 : (q11EdgeS001G025082P03LogY ^ 2) = N3.frac (13212865015450135413921) (969367059100151486071969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P03LogH0 = N3.frac (47292136366449540947935727299228529347469128938062397520872352210851828470468241331994275952003497711129319567301349190164) (47076479421043040705268371065073205996646928971297553917274077247944441163191974133711129384631624884883035307491591196695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P03LogH1 = N3.frac (48965219538910104322835145976960649561287768924863379743839524128582320999771639985931136404943767) (145692425730074049452002498947301635901415466338222869053029439813152811733479412783547449084060965) := rfl
  have hInt19 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (145692425730074049452002498947301635901415466338222869053029439813152811733479412783547449084060965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47076479421043040705268371065073205996646928971297553917274077247944441163191974133711129384631624884883035307491591196695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13212865015450135413921 : Int) * (48965219538910104322835145976960649561287768924863379743839524128582320999771639985931136404943767 : Int) * (47076479421043040705268371065073205996646928971297553917274077247944441163191974133711129384631624884883035307491591196695 : Int) = (215656945406500242667356234155323350822199966764843603598274962907387307276267198283146567371872826246284259809757993469 : Int) * 969367059100151486071969 * 145692425730074049452002498947301635901415466338222869053029439813152811733479412783547449084060965 := rfl
  have hBridge23 : ((q11EdgeS001G025082P03LogY ^ 2) * q11EdgeS001G025082P03LogH1) = N3.frac (215656945406500242667356234155323350822199966764843603598274962907387307276267198283146567371872826246284259809757993469) (47076479421043040705268371065073205996646928971297553917274077247944441163191974133711129384631624884883035307491591196695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47076479421043040705268371065073205996646928971297553917274077247944441163191974133711129384631624884883035307491591196695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47076479421043040705268371065073205996646928971297553917274077247944441163191974133711129384631624884883035307491591196695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47076479421043040705268371065073205996646928971297553917274077247944441163191974133711129384631624884883035307491591196695 + (215656945406500242667356234155323350822199966764843603598274962907387307276267198283146567371872826246284259809757993469 : Int) * 1) * (47076479421043040705268371065073205996646928971297553917274077247944441163191974133711129384631624884883035307491591196695 : Int) = (47292136366449540947935727299228529347469128938062397520872352210851828470468241331994275952003497711129319567301349190164 : Int) * 1 * 47076479421043040705268371065073205996646928971297553917274077247944441163191974133711129384631624884883035307491591196695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082P03LogY ^ 2) * q11EdgeS001G025082P03LogH1)) = N3.frac (47292136366449540947935727299228529347469128938062397520872352210851828470468241331994275952003497711129319567301349190164) (47076479421043040705268371065073205996646928971297553917274077247944441163191974133711129384631624884883035307491591196695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47076479421043040705268371065073205996646928971297553917274077247944441163191974133711129384631624884883035307491591196695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47076479421043040705268371065073205996646928971297553917274077247944441163191974133711129384631624884883035307491591196695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47292136366449540947935727299228529347469128938062397520872352210851828470468241331994275952003497711129319567301349190164 : Int) * 47076479421043040705268371065073205996646928971297553917274077247944441163191974133711129384631624884883035307491591196695 = (47292136366449540947935727299228529347469128938062397520872352210851828470468241331994275952003497711129319567301349190164 : Int) * 47076479421043040705268371065073205996646928971297553917274077247944441163191974133711129384631624884883035307491591196695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082P03LogY ^ 2) * q11EdgeS001G025082P03LogH1)) = q11EdgeS001G025082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P03LogY ^ 2) 0 5 q11EdgeS001G025082P03LogH1 q11EdgeS001G025082P03LogH0 q11EdgeS001G025082P03LogH1_exact hBridge32
theorem q11EdgeS001G025082P03LogP0_exact : (q11EdgeS001G025082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G025082P03LogP0 := by
  have hBridge1 : q11EdgeS001G025082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G025082P03LogP1_exact : (q11EdgeS001G025082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G025082P03LogP1 := by
  have hBridge1 : q11EdgeS001G025082P03LogP1 = N3.frac (13212865015450135413921) (969367059100151486071969) := rfl
  have hBridge2 : q11EdgeS001G025082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082P03LogY = N3.frac (-114947227089) (984564400687) := rfl
  have hInt4 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114947227089 : Int) * (-114947227089 : Int) * (969367059100151486071969 : Int) = (13212865015450135413921 : Int) * 984564400687 * 984564400687 := rfl
  have hBridge8 : (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogY) = N3.frac (13212865015450135413921) (969367059100151486071969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P03LogY ^ 2) = (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogY) := pow_two q11EdgeS001G025082P03LogY
  have hBridge10 : (q11EdgeS001G025082P03LogY ^ 2) = N3.frac (13212865015450135413921) (969367059100151486071969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13212865015450135413921 : Int) * (969367059100151486071969 : Int) = (13212865015450135413921 : Int) * 1 * 969367059100151486071969 := rfl
  have hBridge15 : (q11EdgeS001G025082P03LogP0 * (q11EdgeS001G025082P03LogY ^ 2)) = N3.frac (13212865015450135413921) (969367059100151486071969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13212865015450135413921 : Int) * 969367059100151486071969 = (13212865015450135413921 : Int) * 969367059100151486071969 := rfl
  have hBridge19 : (q11EdgeS001G025082P03LogP0 * (q11EdgeS001G025082P03LogY ^ 2)) = q11EdgeS001G025082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P03LogY ^ 2) 0 q11EdgeS001G025082P03LogP0 q11EdgeS001G025082P03LogP1 q11EdgeS001G025082P03LogP0_exact hBridge19
theorem q11EdgeS001G025082P03LogP2_exact : (q11EdgeS001G025082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G025082P03LogP2 := by
  have hBridge1 : q11EdgeS001G025082P03LogP2 = N3.frac (174579801916506107150421271638495830000594241) (939672495268476584026158423900765800597047536961) := rfl
  have hBridge2 : q11EdgeS001G025082P03LogP1 = N3.frac (13212865015450135413921) (969367059100151486071969) := rfl
  have hBridge3 : q11EdgeS001G025082P03LogY = N3.frac (-114947227089) (984564400687) := rfl
  have hInt4 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114947227089 : Int) * (-114947227089 : Int) * (969367059100151486071969 : Int) = (13212865015450135413921 : Int) * 984564400687 * 984564400687 := rfl
  have hBridge8 : (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogY) = N3.frac (13212865015450135413921) (969367059100151486071969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P03LogY ^ 2) = (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogY) := pow_two q11EdgeS001G025082P03LogY
  have hBridge10 : (q11EdgeS001G025082P03LogY ^ 2) = N3.frac (13212865015450135413921) (969367059100151486071969) := hBridge9.trans hBridge8
  have hInt11 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (939672495268476584026158423900765800597047536961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13212865015450135413921 : Int) * (13212865015450135413921 : Int) * (939672495268476584026158423900765800597047536961 : Int) = (174579801916506107150421271638495830000594241 : Int) * 969367059100151486071969 * 969367059100151486071969 := rfl
  have hBridge15 : (q11EdgeS001G025082P03LogP1 * (q11EdgeS001G025082P03LogY ^ 2)) = N3.frac (174579801916506107150421271638495830000594241) (939672495268476584026158423900765800597047536961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (939672495268476584026158423900765800597047536961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (939672495268476584026158423900765800597047536961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (174579801916506107150421271638495830000594241 : Int) * 939672495268476584026158423900765800597047536961 = (174579801916506107150421271638495830000594241 : Int) * 939672495268476584026158423900765800597047536961 := rfl
  have hBridge19 : (q11EdgeS001G025082P03LogP1 * (q11EdgeS001G025082P03LogY ^ 2)) = q11EdgeS001G025082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P03LogY ^ 2) 1 q11EdgeS001G025082P03LogP1 q11EdgeS001G025082P03LogP2 q11EdgeS001G025082P03LogP1_exact hBridge19
theorem q11EdgeS001G025082P03LogP3_exact : (q11EdgeS001G025082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G025082P03LogP3 := by
  have hBridge1 : q11EdgeS001G025082P03LogP3 = N3.frac (2306699357146818045599575228168372536356756574434528553348503828961) (910887563255704158489896759103161272273398622064566579641452988233546209) := rfl
  have hBridge2 : q11EdgeS001G025082P03LogP2 = N3.frac (174579801916506107150421271638495830000594241) (939672495268476584026158423900765800597047536961) := rfl
  have hBridge3 : q11EdgeS001G025082P03LogY = N3.frac (-114947227089) (984564400687) := rfl
  have hInt4 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114947227089 : Int) * (-114947227089 : Int) * (969367059100151486071969 : Int) = (13212865015450135413921 : Int) * 984564400687 * 984564400687 := rfl
  have hBridge8 : (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogY) = N3.frac (13212865015450135413921) (969367059100151486071969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P03LogY ^ 2) = (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogY) := pow_two q11EdgeS001G025082P03LogY
  have hBridge10 : (q11EdgeS001G025082P03LogY ^ 2) = N3.frac (13212865015450135413921) (969367059100151486071969) := hBridge9.trans hBridge8
  have hInt11 : (939672495268476584026158423900765800597047536961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (910887563255704158489896759103161272273398622064566579641452988233546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (174579801916506107150421271638495830000594241 : Int) * (13212865015450135413921 : Int) * (910887563255704158489896759103161272273398622064566579641452988233546209 : Int) = (2306699357146818045599575228168372536356756574434528553348503828961 : Int) * 939672495268476584026158423900765800597047536961 * 969367059100151486071969 := rfl
  have hBridge15 : (q11EdgeS001G025082P03LogP2 * (q11EdgeS001G025082P03LogY ^ 2)) = N3.frac (2306699357146818045599575228168372536356756574434528553348503828961) (910887563255704158489896759103161272273398622064566579641452988233546209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (910887563255704158489896759103161272273398622064566579641452988233546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (910887563255704158489896759103161272273398622064566579641452988233546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2306699357146818045599575228168372536356756574434528553348503828961 : Int) * 910887563255704158489896759103161272273398622064566579641452988233546209 = (2306699357146818045599575228168372536356756574434528553348503828961 : Int) * 910887563255704158489896759103161272273398622064566579641452988233546209 := rfl
  have hBridge19 : (q11EdgeS001G025082P03LogP2 * (q11EdgeS001G025082P03LogY ^ 2)) = q11EdgeS001G025082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P03LogY ^ 2) 2 q11EdgeS001G025082P03LogP2 q11EdgeS001G025082P03LogP3 q11EdgeS001G025082P03LogP2_exact hBridge19
theorem q11EdgeS001G025082P03LogP4_exact : (q11EdgeS001G025082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G025082P03LogP4 := by
  have hBridge1 : q11EdgeS001G025082P03LogP4 = N3.frac (30478107237206509443193889781650569063068352891551102972515131901148362801030413122366081) (882984398364085148193954539074555369099487674777108297291087514019107949899875228991196661115521) := rfl
  have hBridge2 : q11EdgeS001G025082P03LogP3 = N3.frac (2306699357146818045599575228168372536356756574434528553348503828961) (910887563255704158489896759103161272273398622064566579641452988233546209) := rfl
  have hBridge3 : q11EdgeS001G025082P03LogY = N3.frac (-114947227089) (984564400687) := rfl
  have hInt4 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114947227089 : Int) * (-114947227089 : Int) * (969367059100151486071969 : Int) = (13212865015450135413921 : Int) * 984564400687 * 984564400687 := rfl
  have hBridge8 : (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogY) = N3.frac (13212865015450135413921) (969367059100151486071969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P03LogY ^ 2) = (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogY) := pow_two q11EdgeS001G025082P03LogY
  have hBridge10 : (q11EdgeS001G025082P03LogY ^ 2) = N3.frac (13212865015450135413921) (969367059100151486071969) := hBridge9.trans hBridge8
  have hInt11 : (910887563255704158489896759103161272273398622064566579641452988233546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (882984398364085148193954539074555369099487674777108297291087514019107949899875228991196661115521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2306699357146818045599575228168372536356756574434528553348503828961 : Int) * (13212865015450135413921 : Int) * (882984398364085148193954539074555369099487674777108297291087514019107949899875228991196661115521 : Int) = (30478107237206509443193889781650569063068352891551102972515131901148362801030413122366081 : Int) * 910887563255704158489896759103161272273398622064566579641452988233546209 * 969367059100151486071969 := rfl
  have hBridge15 : (q11EdgeS001G025082P03LogP3 * (q11EdgeS001G025082P03LogY ^ 2)) = N3.frac (30478107237206509443193889781650569063068352891551102972515131901148362801030413122366081) (882984398364085148193954539074555369099487674777108297291087514019107949899875228991196661115521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (882984398364085148193954539074555369099487674777108297291087514019107949899875228991196661115521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (882984398364085148193954539074555369099487674777108297291087514019107949899875228991196661115521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30478107237206509443193889781650569063068352891551102972515131901148362801030413122366081 : Int) * 882984398364085148193954539074555369099487674777108297291087514019107949899875228991196661115521 = (30478107237206509443193889781650569063068352891551102972515131901148362801030413122366081 : Int) * 882984398364085148193954539074555369099487674777108297291087514019107949899875228991196661115521 := rfl
  have hBridge19 : (q11EdgeS001G025082P03LogP3 * (q11EdgeS001G025082P03LogY ^ 2)) = q11EdgeS001G025082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P03LogY ^ 2) 3 q11EdgeS001G025082P03LogP3 q11EdgeS001G025082P03LogP4 q11EdgeS001G025082P03LogP3_exact hBridge19
theorem q11EdgeS001G025082P03LogP5_exact : (q11EdgeS001G025082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G025082P03LogP5 := by
  have hBridge1 : q11EdgeS001G025082P03LogP5 = N3.frac (402703116851623470368992254017704469741378499690239127733361745815050833563021481440181009643702100893825613601) (855935989473509831004879473910421927211762344932682798495892313598989839330763166067475079720574997906964278318028930849) := rfl
  have hBridge2 : q11EdgeS001G025082P03LogP4 = N3.frac (30478107237206509443193889781650569063068352891551102972515131901148362801030413122366081) (882984398364085148193954539074555369099487674777108297291087514019107949899875228991196661115521) := rfl
  have hBridge3 : q11EdgeS001G025082P03LogY = N3.frac (-114947227089) (984564400687) := rfl
  have hInt4 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114947227089 : Int) * (-114947227089 : Int) * (969367059100151486071969 : Int) = (13212865015450135413921 : Int) * 984564400687 * 984564400687 := rfl
  have hBridge8 : (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogY) = N3.frac (13212865015450135413921) (969367059100151486071969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P03LogY ^ 2) = (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogY) := pow_two q11EdgeS001G025082P03LogY
  have hBridge10 : (q11EdgeS001G025082P03LogY ^ 2) = N3.frac (13212865015450135413921) (969367059100151486071969) := hBridge9.trans hBridge8
  have hInt11 : (882984398364085148193954539074555369099487674777108297291087514019107949899875228991196661115521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (855935989473509831004879473910421927211762344932682798495892313598989839330763166067475079720574997906964278318028930849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30478107237206509443193889781650569063068352891551102972515131901148362801030413122366081 : Int) * (13212865015450135413921 : Int) * (855935989473509831004879473910421927211762344932682798495892313598989839330763166067475079720574997906964278318028930849 : Int) = (402703116851623470368992254017704469741378499690239127733361745815050833563021481440181009643702100893825613601 : Int) * 882984398364085148193954539074555369099487674777108297291087514019107949899875228991196661115521 * 969367059100151486071969 := rfl
  have hBridge15 : (q11EdgeS001G025082P03LogP4 * (q11EdgeS001G025082P03LogY ^ 2)) = N3.frac (402703116851623470368992254017704469741378499690239127733361745815050833563021481440181009643702100893825613601) (855935989473509831004879473910421927211762344932682798495892313598989839330763166067475079720574997906964278318028930849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (855935989473509831004879473910421927211762344932682798495892313598989839330763166067475079720574997906964278318028930849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (855935989473509831004879473910421927211762344932682798495892313598989839330763166067475079720574997906964278318028930849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (402703116851623470368992254017704469741378499690239127733361745815050833563021481440181009643702100893825613601 : Int) * 855935989473509831004879473910421927211762344932682798495892313598989839330763166067475079720574997906964278318028930849 = (402703116851623470368992254017704469741378499690239127733361745815050833563021481440181009643702100893825613601 : Int) * 855935989473509831004879473910421927211762344932682798495892313598989839330763166067475079720574997906964278318028930849 := rfl
  have hBridge19 : (q11EdgeS001G025082P03LogP4 * (q11EdgeS001G025082P03LogY ^ 2)) = q11EdgeS001G025082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P03LogY ^ 2) 4 q11EdgeS001G025082P03LogP4 q11EdgeS001G025082P03LogP5 q11EdgeS001G025082P03LogP4_exact hBridge19
theorem q11EdgeS001G025082P03LogP6_exact : (q11EdgeS001G025082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G025082P03LogP6 := by
  have hBridge1 : q11EdgeS001G025082P03LogP6 = N3.frac (5320861924261543631782629255091905385720888253179636138591447419664734599204719426291986231376139601959160217376220565666477942339521) (829716152893914444617040254711179514620995292269439268561208832052620914350812132941639789927042427310699282918444595620843993252788815738271681) := rfl
  have hBridge2 : q11EdgeS001G025082P03LogP5 = N3.frac (402703116851623470368992254017704469741378499690239127733361745815050833563021481440181009643702100893825613601) (855935989473509831004879473910421927211762344932682798495892313598989839330763166067475079720574997906964278318028930849) := rfl
  have hBridge3 : q11EdgeS001G025082P03LogY = N3.frac (-114947227089) (984564400687) := rfl
  have hInt4 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114947227089 : Int) * (-114947227089 : Int) * (969367059100151486071969 : Int) = (13212865015450135413921 : Int) * 984564400687 * 984564400687 := rfl
  have hBridge8 : (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogY) = N3.frac (13212865015450135413921) (969367059100151486071969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P03LogY ^ 2) = (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogY) := pow_two q11EdgeS001G025082P03LogY
  have hBridge10 : (q11EdgeS001G025082P03LogY ^ 2) = N3.frac (13212865015450135413921) (969367059100151486071969) := hBridge9.trans hBridge8
  have hInt11 : (855935989473509831004879473910421927211762344932682798495892313598989839330763166067475079720574997906964278318028930849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (829716152893914444617040254711179514620995292269439268561208832052620914350812132941639789927042427310699282918444595620843993252788815738271681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (402703116851623470368992254017704469741378499690239127733361745815050833563021481440181009643702100893825613601 : Int) * (13212865015450135413921 : Int) * (829716152893914444617040254711179514620995292269439268561208832052620914350812132941639789927042427310699282918444595620843993252788815738271681 : Int) = (5320861924261543631782629255091905385720888253179636138591447419664734599204719426291986231376139601959160217376220565666477942339521 : Int) * 855935989473509831004879473910421927211762344932682798495892313598989839330763166067475079720574997906964278318028930849 * 969367059100151486071969 := rfl
  have hBridge15 : (q11EdgeS001G025082P03LogP5 * (q11EdgeS001G025082P03LogY ^ 2)) = N3.frac (5320861924261543631782629255091905385720888253179636138591447419664734599204719426291986231376139601959160217376220565666477942339521) (829716152893914444617040254711179514620995292269439268561208832052620914350812132941639789927042427310699282918444595620843993252788815738271681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (829716152893914444617040254711179514620995292269439268561208832052620914350812132941639789927042427310699282918444595620843993252788815738271681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (829716152893914444617040254711179514620995292269439268561208832052620914350812132941639789927042427310699282918444595620843993252788815738271681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5320861924261543631782629255091905385720888253179636138591447419664734599204719426291986231376139601959160217376220565666477942339521 : Int) * 829716152893914444617040254711179514620995292269439268561208832052620914350812132941639789927042427310699282918444595620843993252788815738271681 = (5320861924261543631782629255091905385720888253179636138591447419664734599204719426291986231376139601959160217376220565666477942339521 : Int) * 829716152893914444617040254711179514620995292269439268561208832052620914350812132941639789927042427310699282918444595620843993252788815738271681 := rfl
  have hBridge19 : (q11EdgeS001G025082P03LogP5 * (q11EdgeS001G025082P03LogY ^ 2)) = q11EdgeS001G025082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P03LogY ^ 2) 5 q11EdgeS001G025082P03LogP5 q11EdgeS001G025082P03LogP6 q11EdgeS001G025082P03LogP5_exact hBridge19
def q11EdgeS001G025082P03LogPositive : QI := ⟨((633168097561 : Rat) / 549755813888), ((1266336195127 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G025082P03LogPositive_exact : logPos q11EdgeS001G025082P03LogArgument q11EdgeS001G025082P03LogK = q11EdgeS001G025082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G025082P03LogArgument q11EdgeS001G025082P03LogK q11EdgeS001G025082P03LogDown q11EdgeS001G025082P03LogUp q11EdgeS001G025082P03LogY q11EdgeS001G025082P03LogH0 q11EdgeS001G025082P03LogP6 q11EdgeS001G025082P03LogPositive
    q11EdgeS001G025082P03LogDown_exact q11EdgeS001G025082P03LogUp_exact q11EdgeS001G025082P03LogY_exact q11EdgeS001G025082P03LogH0_exact q11EdgeS001G025082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P03LogDown = N3.frac (434808586799) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G025082P03LogUp = N3.frac (869617173599) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G025082P03LogY = N3.frac (-114947227089) (984564400687) := rfl
  have hBridge7 : q11EdgeS001G025082P03LogH0 = N3.frac (47292136366449540947935727299228529347469128938062397520872352210851828470468241331994275952003497711129319567301349190164) (47076479421043040705268371065073205996646928971297553917274077247944441163191974133711129384631624884883035307491591196695) := rfl
  have hBridge8 : q11EdgeS001G025082P03LogP6 = N3.frac (5320861924261543631782629255091905385720888253179636138591447419664734599204719426291986231376139601959160217376220565666477942339521) (829716152893914444617040254711179514620995292269439268561208832052620914350812132941639789927042427310699282918444595620843993252788815738271681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (434808586799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434808586798 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G025082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (984564400687 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 984564400686 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-114947227089 : Int) * 1 < (0 : Int) * 984564400687 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114947227088 rfl
  have hBridge16 : q11EdgeS001G025082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G025082P03LogY) = N3.frac (114947227089) (984564400687) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-114947227089) (984564400687))
  have hInt18 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (47076479421043040705268371065073205996646928971297553917274077247944441163191974133711129384631624884883035307491591196695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46349825747633130108414699561180532939870378154164633597310021042343361016511239176885704105761750863051861023613919247866017810129465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-114947227089 : Int) * (47292136366449540947935727299228529347469128938062397520872352210851828470468241331994275952003497711129319567301349190164 : Int) * (46349825747633130108414699561180532939870378154164633597310021042343361016511239176885704105761750863051861023613919247866017810129465 : Int) = (-5436099938438230704002172371640798417411034951460479823483504886962376337325788466551201879103077715923473618948639404257867553152596 : Int) * 984564400687 * 47076479421043040705268371065073205996646928971297553917274077247944441163191974133711129384631624884883035307491591196695 := rfl
  have hBridge22 : (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogH0) = N3.frac (-5436099938438230704002172371640798417411034951460479823483504886962376337325788466551201879103077715923473618948639404257867553152596) (46349825747633130108414699561180532939870378154164633597310021042343361016511239176885704105761750863051861023613919247866017810129465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46349825747633130108414699561180532939870378154164633597310021042343361016511239176885704105761750863051861023613919247866017810129465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46349825747633130108414699561180532939870378154164633597310021042343361016511239176885704105761750863051861023613919247866017810129465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5436099938438230704002172371640798417411034951460479823483504886962376337325788466551201879103077715923473618948639404257867553152596 : Int) * (46349825747633130108414699561180532939870378154164633597310021042343361016511239176885704105761750863051861023613919247866017810129465 : Int) = (-10872199876876461408004344743281596834822069902920959646967009773924752674651576933102403758206155431846947237897278808515735106305192 : Int) * 1 * 46349825747633130108414699561180532939870378154164633597310021042343361016511239176885704105761750863051861023613919247866017810129465 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogH0)) = N3.frac (-10872199876876461408004344743281596834822069902920959646967009773924752674651576933102403758206155431846947237897278808515735106305192) (46349825747633130108414699561180532939870378154164633597310021042343361016511239176885704105761750863051861023613919247866017810129465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (829716152893914444617040254711179514620995292269439268561208832052620914350812132941639789927042427310699282918444595620843993252788815738271681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (816908986814320135853828691607466287091691783880708877576510214506139946585409305341413750116551106899580400629479059585650330902055892058727931052949044847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114947227089 : Int) * (5320861924261543631782629255091905385720888253179636138591447419664734599204719426291986231376139601959160217376220565666477942339521 : Int) * (816908986814320135853828691607466287091691783880708877576510214506139946585409305341413750116551106899580400629479059585650330902055892058727931052949044847 : Int) = (611618323917305174472199682870544157938161080009032161533062183141405332219700282694514738558854415802565658810479029110216676672910368326484369 : Int) * 984564400687 * 829716152893914444617040254711179514620995292269439268561208832052620914350812132941639789927042427310699282918444595620843993252788815738271681 := rfl
  have hBridge32 : ((-q11EdgeS001G025082P03LogY) * q11EdgeS001G025082P03LogP6) = N3.frac (611618323917305174472199682870544157938161080009032161533062183141405332219700282694514738558854415802565658810479029110216676672910368326484369) (816908986814320135853828691607466287091691783880708877576510214506139946585409305341413750116551106899580400629479059585650330902055892058727931052949044847) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (984564400687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-114947227089 : Int) * (-114947227089 : Int) * (969367059100151486071969 : Int) = (13212865015450135413921 : Int) * 984564400687 * 984564400687 := rfl
  have hBridge37 : (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogY) = N3.frac (13212865015450135413921) (969367059100151486071969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G025082P03LogY ^ 2) = (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogY) := pow_two q11EdgeS001G025082P03LogY
  have hBridge39 : (q11EdgeS001G025082P03LogY ^ 2) = N3.frac (13212865015450135413921) (969367059100151486071969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 969367059100151486071969 - (13212865015450135413921 : Int) * 1) * (969367059100151486071969 : Int) = (956154194084701350658048 : Int) * 1 * 969367059100151486071969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G025082P03LogY ^ 2)) = N3.frac (956154194084701350658048) (969367059100151486071969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (816908986814320135853828691607466287091691783880708877576510214506139946585409305341413750116551106899580400629479059585650330902055892058727931052949044847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (969367059100151486071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (805774186976263559456328822457446974106739760709685639549551980534620003350015984647712947600280245524000062710655423750299097476114769156144666330869530624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (956154194084701350658048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (611618323917305174472199682870544157938161080009032161533062183141405332219700282694514738558854415802565658810479029110216676672910368326484369 : Int) * 969367059100151486071969 * (805774186976263559456328822457446974106739760709685639549551980534620003350015984647712947600280245524000062710655423750299097476114769156144666330869530624 : Int) = (611618323917305174472199682870544157938161080009032161533062183141405332219700282694514738558854415802565658810479029110216676672910368326484369 : Int) * 816908986814320135853828691607466287091691783880708877576510214506139946585409305341413750116551106899580400629479059585650330902055892058727931052949044847 * (956154194084701350658048 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G025082P03LogY) * q11EdgeS001G025082P03LogP6) / ((1 : Rat) - (q11EdgeS001G025082P03LogY ^ 2))) = N3.frac (611618323917305174472199682870544157938161080009032161533062183141405332219700282694514738558854415802565658810479029110216676672910368326484369) (805774186976263559456328822457446974106739760709685639549551980534620003350015984647712947600280245524000062710655423750299097476114769156144666330869530624) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (805774186976263559456328822457446974106739760709685639549551980534620003350015984647712947600280245524000062710655423750299097476114769156144666330869530624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (402887093488131779728164411228723487053369880354842819774775990267310001675007992323856473800140122762000031355327711875149548738057384578072333165434765312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (611618323917305174472199682870544157938161080009032161533062183141405332219700282694514738558854415802565658810479029110216676672910368326484369 : Int) * (402887093488131779728164411228723487053369880354842819774775990267310001675007992323856473800140122762000031355327711875149548738057384578072333165434765312 : Int) = (611618323917305174472199682870544157938161080009032161533062183141405332219700282694514738558854415802565658810479029110216676672910368326484369 : Int) * 1 * 805774186976263559456328822457446974106739760709685639549551980534620003350015984647712947600280245524000062710655423750299097476114769156144666330869530624 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G025082P03LogY) * q11EdgeS001G025082P03LogP6) / ((1 : Rat) - (q11EdgeS001G025082P03LogY ^ 2)))) = N3.frac (611618323917305174472199682870544157938161080009032161533062183141405332219700282694514738558854415802565658810479029110216676672910368326484369) (402887093488131779728164411228723487053369880354842819774775990267310001675007992323856473800140122762000031355327711875149548738057384578072333165434765312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G025082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G025082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G025082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G025082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((869617173599 : Int) * 549755813888 - (434808586799 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G025082P03LogUp - q11EdgeS001G025082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (869617173598 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (434808586799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (869617173598 : Int) = (1 : Int) * 1099511627776 * (434808586799 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G025082P03LogUp - q11EdgeS001G025082P03LogDown) / q11EdgeS001G025082P03LogDown) = N3.frac (1) (869617173598) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (46349825747633130108414699561180532939870378154164633597310021042343361016511239176885704105761750863051861023613919247866017810129465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (402887093488131779728164411228723487053369880354842819774775990267310001675007992323856473800140122762000031355327711875149548738057384578072333165434765312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (22158790141847247885049042617579791787935343419516355087612679464702050092125439577812106059007706751910001724543024153133225180593156151793978324098912092160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-10872199876876461408004344743281596834822069902920959646967009773924752674651576933102403758206155431846947237897278808515735106305192 : Int) * 402887093488131779728164411228723487053369880354842819774775990267310001675007992323856473800140122762000031355327711875149548738057384578072333165434765312 - (611618323917305174472199682870544157938161080009032161533062183141405332219700282694514738558854415802565658810479029110216676672910368326484369 : Int) * 46349825747633130108414699561180532939870378154164633597310021042343361016511239176885704105761750863051861023613919247866017810129465) * (22158790141847247885049042617579791787935343419516355087612679464702050092125439577812106059007706751910001724543024153133225180593156151793978324098912092160 : Int) = (-5197749755634940112484551207381082291991902485252185350143013496808370868754172778757211404949164119128559642508897345231743171250185897170936935079516132903 : Int) * 46349825747633130108414699561180532939870378154164633597310021042343361016511239176885704105761750863051861023613919247866017810129465 * 402887093488131779728164411228723487053369880354842819774775990267310001675007992323856473800140122762000031355327711875149548738057384578072333165434765312 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082P03LogY) * q11EdgeS001G025082P03LogP6) / ((1 : Rat) - (q11EdgeS001G025082P03LogY ^ 2))))) = N3.frac (-5197749755634940112484551207381082291991902485252185350143013496808370868754172778757211404949164119128559642508897345231743171250185897170936935079516132903) (22158790141847247885049042617579791787935343419516355087612679464702050092125439577812106059007706751910001724543024153133225180593156151793978324098912092160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G025082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (22158790141847247885049042617579791787935343419516355087612679464702050092125439577812106059007706751910001724543024153133225180593156151793978324098912092160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2113226904091572559838203679807643107217344610168109425317066141576962479794067342549524885082979846182823345617582717240641134318652739695928413782016000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5197749755634940112484551207381082291991902485252185350143013496808370868754172778757211404949164119128559642508897345231743171250185897170936935079516132903 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 22158790141847247885049042617579791787935343419516355087612679464702050092125439577812106059007706751910001724543024153133225180593156151793978324098912092160) * (2113226904091572559838203679807643107217344610168109425317066141576962479794067342549524885082979846182823345617582717240641134318652739695928413782016000000000000000000000 : Int) = (2433858496403400499024097249093703264907632100548766581805632637180952849180876470335323105194599351670949612635332351529418730728746820278272642860299130176937207786104969 : Int) * 22158790141847247885049042617579791787935343419516355087612679464702050092125439577812106059007706751910001724543024153133225180593156151793978324098912092160 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082P03LogY) * q11EdgeS001G025082P03LogP6) / ((1 : Rat) - (q11EdgeS001G025082P03LogY ^ 2))))) + ((q11EdgeS001G025082P03LogK : Rat) * L2.lo)) = N3.frac (2433858496403400499024097249093703264907632100548766581805632637180952849180876470335323105194599351670949612635332351529418730728746820278272642860299130176937207786104969) (2113226904091572559838203679807643107217344610168109425317066141576962479794067342549524885082979846182823345617582717240641134318652739695928413782016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (46349825747633130108414699561180532939870378154164633597310021042343361016511239176885704105761750863051861023613919247866017810129465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (402887093488131779728164411228723487053369880354842819774775990267310001675007992323856473800140122762000031355327711875149548738057384578072333165434765312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (22158790141847247885049042617579791787935343419516355087612679464702050092125439577812106059007706751910001724543024153133225180593156151793978324098912092160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-10872199876876461408004344743281596834822069902920959646967009773924752674651576933102403758206155431846947237897278808515735106305192 : Int) * 402887093488131779728164411228723487053369880354842819774775990267310001675007992323856473800140122762000031355327711875149548738057384578072333165434765312 + (611618323917305174472199682870544157938161080009032161533062183141405332219700282694514738558854415802565658810479029110216676672910368326484369 : Int) * 46349825747633130108414699561180532939870378154164633597310021042343361016511239176885704105761750863051861023613919247866017810129465) * (22158790141847247885049042617579791787935343419516355087612679464702050092125439577812106059007706751910001724543024153133225180593156151793978324098912092160 : Int) = (-5197749755567662096853647638189140326876142627878987631342019959039734028608618192213044373852767497887085656770615122762590478048062062736916794563602852313 : Int) * 46349825747633130108414699561180532939870378154164633597310021042343361016511239176885704105761750863051861023613919247866017810129465 * 402887093488131779728164411228723487053369880354842819774775990267310001675007992323856473800140122762000031355327711875149548738057384578072333165434765312 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082P03LogY) * q11EdgeS001G025082P03LogP6) / ((1 : Rat) - (q11EdgeS001G025082P03LogY ^ 2))))) = N3.frac (-5197749755567662096853647638189140326876142627878987631342019959039734028608618192213044373852767497887085656770615122762590478048062062736916794563602852313) (22158790141847247885049042617579791787935343419516355087612679464702050092125439577812106059007706751910001724543024153133225180593156151793978324098912092160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (22158790141847247885049042617579791787935343419516355087612679464702050092125439577812106059007706751910001724543024153133225180593156151793978324098912092160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (869617173598 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (22158790141847247885049042617579791787935343419516355087612679464702050092125439577812106059007706751910001724543024153133225180593156151793978324098912092160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5197749755567662096853647638189140326876142627878987631342019959039734028608618192213044373852767497887085656770615122762590478048062062736916794563602852313 : Int) * 869617173598 + (1 : Int) * 22158790141847247885049042617579791787935343419516355087612679464702050092125439577812106059007706751910001724543024153133225180593156151793978324098912092160) * (22158790141847247885049042617579791787935343419516355087612679464702050092125439577812106059007706751910001724543024153133225180593156151793978324098912092160 : Int) = (-5197749755542181010676190608656755806041462827542527598234654845759699548743026311666658826552779266429270662194678160478000543084865971308531567081877842393 : Int) * 22158790141847247885049042617579791787935343419516355087612679464702050092125439577812106059007706751910001724543024153133225180593156151793978324098912092160 * 869617173598 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082P03LogY) * q11EdgeS001G025082P03LogP6) / ((1 : Rat) - (q11EdgeS001G025082P03LogY ^ 2))))) + ((q11EdgeS001G025082P03LogUp - q11EdgeS001G025082P03LogDown) / q11EdgeS001G025082P03LogDown)) = N3.frac (-5197749755542181010676190608656755806041462827542527598234654845759699548743026311666658826552779266429270662194678160478000543084865971308531567081877842393) (22158790141847247885049042617579791787935343419516355087612679464702050092125439577812106059007706751910001724543024153133225180593156151793978324098912092160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G025082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (22158790141847247885049042617579791787935343419516355087612679464702050092125439577812106059007706751910001724543024153133225180593156151793978324098912092160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2113226904091572559838203679807643107217344610168109425317066141576962479794067342549524885082979846182823345617582717240641134318652739695928413782016000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5197749755542181010676190608656755806041462827542527598234654845759699548743026311666658826552779266429270662194678160478000543084865971308531567081877842393 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 22158790141847247885049042617579791787935343419516355087612679464702050092125439577812106059007706751910001724543024153133225180593156151793978324098912092160) * (2113226904091572559838203679807643107217344610168109425317066141576962479794067342549524885082979846182823345617582717240641134318652739695928413782016000000000000000000000 : Int) = (2433858496412246696329078307119828312755431186446671677429052335694718568612407596931769779406162054980477314245156970656459844736163161503770062061084252362986474281637751 : Int) * 22158790141847247885049042617579791787935343419516355087612679464702050092125439577812106059007706751910001724543024153133225180593156151793978324098912092160 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082P03LogY) * q11EdgeS001G025082P03LogP6) / ((1 : Rat) - (q11EdgeS001G025082P03LogY ^ 2))))) + ((q11EdgeS001G025082P03LogUp - q11EdgeS001G025082P03LogDown) / q11EdgeS001G025082P03LogDown)) + ((q11EdgeS001G025082P03LogK : Rat) * L2.hi)) = N3.frac (2433858496412246696329078307119828312755431186446671677429052335694718568612407596931769779406162054980477314245156970656459844736163161503770062061084252362986474281637751) (2113226904091572559838203679807643107217344610168109425317066141576962479794067342549524885082979846182823345617582717240641134318652739695928413782016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2113226904091572559838203679807643107217344610168109425317066141576962479794067342549524885082979846182823345617582717240641134318652739695928413782016000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1266336195122 : Int) * 2113226904091572559838203679807643107217344610168109425317066141576962479794067342549524885082979846182823345617582717240641134318652739695928413782016000000000000000000000 ≤ (2433858496403400499024097249093703264907632100548766581805632637180952849180876470335323105194599351670949612635332351529418730728746820278272642860299130176937207786104969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185114932543349977071464302394638435566404790023049975717051472997471475965326118581820742914743039506859507245546877743400781004600092850033836595200227040615699992018944 rfl
  have hInt115 : (2433858496403400499024097249093703264907632100548766581805632637180952849180876470335323105194599351670949612635332351529418730728746820278272642860299130176937207786104969 : Int) * 1099511627776 < ((1266336195122 : Int)+1) * 2113226904091572559838203679807643107217344610168109425317066141576962479794067342549524885082979846182823345617582717240641134318652739695928413782016000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1928111971548222582766739377413004671650939820145059449600014668579491003828741223967704142168236806675963838372035839497240353314052646845894577186815772959384300007981055 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082P03LogY) * q11EdgeS001G025082P03LogP6) / ((1 : Rat) - (q11EdgeS001G025082P03LogY ^ 2))))) + ((q11EdgeS001G025082P03LogK : Rat) * L2.lo))) = N3.frac (1266336195122) 1099511627776 := root129_rdn_cert (1266336195122 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2113226904091572559838203679807643107217344610168109425317066141576962479794067342549524885082979846182823345617582717240641134318652739695928413782016000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1266336195127 : Int)-1) * 2113226904091572559838203679807643107217344610168109425317066141576962479794067342549524885082979846182823345617582717240641134318652739695928413782016000000000000000000000 < (2433858496412246696329078307119828312755431186446671677429052335694718568612407596931769779406162054980477314245156970656459844736163161503770062061084252362986474281637751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1458704114604447160870110476023524441307504586621738494942501022360123940859266168320590519132569221557848735027415409551572120718911194808606853453216750074683869181771775 rfl
  have hInt119 : (2433858496412246696329078307119828312755431186446671677429052335694718568612407596931769779406162054980477314245156970656459844736163161503770062061084252362986474281637751 : Int) * 1099511627776 ≤ (1266336195127 : Int) * 2113226904091572559838203679807643107217344610168109425317066141576962479794067342549524885082979846182823345617582717240641134318652739695928413782016000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 654522789487125398968093203784118665909840023546370930374565119216838538934801174228934365950410624624974610590167307689069013599741544887321560328799249925316130818228224 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082P03LogY) * q11EdgeS001G025082P03LogP6) / ((1 : Rat) - (q11EdgeS001G025082P03LogY ^ 2))))) + ((q11EdgeS001G025082P03LogUp - q11EdgeS001G025082P03LogDown) / q11EdgeS001G025082P03LogDown)) + ((q11EdgeS001G025082P03LogK : Rat) * L2.hi))) = N3.frac (1266336195127) 1099511627776 := root129_rup_cert (1266336195127 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G025082P03LogPositive.lo = N3.frac (633168097561) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G025082P03LogPositive.hi = N3.frac (1266336195127) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1266336195122 : Int) * 549755813888 = (633168097561 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082P03LogY) * q11EdgeS001G025082P03LogP6) / ((1 : Rat) - (q11EdgeS001G025082P03LogY ^ 2))))) + ((q11EdgeS001G025082P03LogK : Rat) * L2.lo))) = q11EdgeS001G025082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1266336195127 : Int) * 1099511627776 = (1266336195127 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G025082P03LogY * q11EdgeS001G025082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082P03LogY) * q11EdgeS001G025082P03LogP6) / ((1 : Rat) - (q11EdgeS001G025082P03LogY ^ 2))))) + ((q11EdgeS001G025082P03LogUp - q11EdgeS001G025082P03LogDown) / q11EdgeS001G025082P03LogDown)) + ((q11EdgeS001G025082P03LogK : Rat) * L2.hi))) = q11EdgeS001G025082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G025082P03LogValue : QI := ⟨((633168097561 : Rat) / 549755813888), ((1266336195127 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G025082P03LogValue_exact : logI q11EdgeS001G025082P03LogArgument = q11EdgeS001G025082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G025082P03LogArgument q11EdgeS001G025082P03LogK q11EdgeS001G025082P03LogPositive q11EdgeS001G025082P03LogValue q11EdgeS001G025082P03LogK_exact q11EdgeS001G025082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P03LogArgument = N3.frac (310514168502322082173216108725661454391601) (98150642956086326553591252102159751562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98150642956086326553591252102159751562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98150642956086326553591252102159751562499 rfl
  have hInt7 : (0 : Int) * 98150642956086326553591252102159751562500 < (310514168502322082173216108725661454391601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310514168502322082173216108725661454391600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G025082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082P03LogPositive.lo = N3.frac (633168097561) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G025082P03LogPositive.hi = N3.frac (1266336195127) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G025082P03LogValue.lo = N3.frac (633168097561) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G025082P03LogValue.hi = N3.frac (1266336195127) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (633168097561 : Int) * 549755813888 = (633168097561 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G025082P03LogPositive.lo = q11EdgeS001G025082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1266336195127 : Int) * 1099511627776 = (1266336195127 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G025082P03LogPositive.hi = q11EdgeS001G025082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G025082P03AtanMagnitude : Rat := ((556075068671394844551 : Rat) / 35981752381250000000)
def q11EdgeS001G025082P03AtanReduced : Rat := ((35981752381250000000 : Rat) / 556075068671394844551)
def q11EdgeS001G025082P03AtanRatio : Rat := ((35981752381250000000 : Rat) / 556075068671394844551)
def q11EdgeS001G025082P03AtanDown : Rat := ((71145709203 : Rat) / 1099511627776)
def q11EdgeS001G025082P03AtanUp : Rat := ((17786427301 : Rat) / 274877906944)
def q11EdgeS001G025082P03AtanIndex : Nat := 0
theorem q11EdgeS001G025082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G025082P03AtanArgument = q11EdgeS001G025082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G025082P03AtanArgument = N3.frac (556075068671394844551) (35981752381250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (35981752381250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35981752381249999999 rfl
  have hInt5 : (0 : Int) * 35981752381250000000 ≤ (556075068671394844551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556075068671394844551 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G025082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G025082P03AtanMagnitude = N3.frac (556075068671394844551) (35981752381250000000) := rfl
  have hInt8 : (35981752381250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35981752381250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (556075068671394844551 : Int) * 35981752381250000000 = (556075068671394844551 : Int) * 35981752381250000000 := rfl
  have hBridge11 : q11EdgeS001G025082P03AtanArgument = q11EdgeS001G025082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G025082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G025082P03AtanMagnitude = q11EdgeS001G025082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G025082P03AtanMagnitude = N3.frac (556075068671394844551) (35981752381250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (35981752381250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35981752381249999999 rfl
  have hInt5 : (1 : Int) * 35981752381250000000 < (556075068671394844551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 520093316290144844550 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G025082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (35981752381250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (556075068671394844551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (556075068671394844551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 35981752381250000000 * (556075068671394844551 : Int) = (35981752381250000000 : Int) * 1 * (556075068671394844551 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G025082P03AtanMagnitude) = N3.frac (35981752381250000000) (556075068671394844551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G025082P03AtanReduced = N3.frac (35981752381250000000) (556075068671394844551) := rfl
  have hInt14 : (556075068671394844551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (556075068671394844551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (35981752381250000000 : Int) * 556075068671394844551 = (35981752381250000000 : Int) * 556075068671394844551 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G025082P03AtanMagnitude) = q11EdgeS001G025082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G025082P03AtanIndex_exact : atIdx q11EdgeS001G025082P03AtanReduced = q11EdgeS001G025082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G025082P03AtanReduced = N3.frac (35981752381250000000) (556075068671394844551) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (556075068671394844551 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556075068671394844550 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (35981752381250000000 : Int) * 8 < (1 : Int) * 556075068671394844551 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268221049621394844550 rfl
  have hBridge13 : q11EdgeS001G025082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G025082P03AtanIndex]
theorem q11EdgeS001G025082P03AtanRatio_exact : (q11EdgeS001G025082P03AtanReduced - (q11EdgeS001G025082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G025082P03AtanReduced * ((q11EdgeS001G025082P03AtanIndex : Rat) / 4)) = q11EdgeS001G025082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G025082P03AtanReduced = N3.frac (35981752381250000000) (556075068671394844551) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G025082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G025082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G025082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G025082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (556075068671394844551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (556075068671394844551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((35981752381250000000 : Int) * 1 - (0 : Int) * 556075068671394844551) * (556075068671394844551 : Int) = (35981752381250000000 : Int) * 556075068671394844551 * 1 := rfl
  have hBridge16 : (q11EdgeS001G025082P03AtanReduced - ((q11EdgeS001G025082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (35981752381250000000) (556075068671394844551) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (556075068671394844551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35981752381250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 556075068671394844551 * 1 := rfl
  have hBridge22 : (q11EdgeS001G025082P03AtanReduced * ((q11EdgeS001G025082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G025082P03AtanReduced * ((q11EdgeS001G025082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (556075068671394844551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (556075068671394844551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (35981752381250000000 : Int) * 1 * (556075068671394844551 : Int) = (35981752381250000000 : Int) * 556075068671394844551 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082P03AtanReduced - ((q11EdgeS001G025082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082P03AtanReduced * ((q11EdgeS001G025082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (35981752381250000000) (556075068671394844551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G025082P03AtanRatio = N3.frac (35981752381250000000) (556075068671394844551) := rfl
  have hInt35 : (556075068671394844551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (556075068671394844551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (35981752381250000000 : Int) * 556075068671394844551 = (35981752381250000000 : Int) * 556075068671394844551 := rfl
  have hBridge38 : ((q11EdgeS001G025082P03AtanReduced - ((q11EdgeS001G025082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082P03AtanReduced * ((q11EdgeS001G025082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G025082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G025082P03AtanDown_exact : rdn q11EdgeS001G025082P03AtanRatio = q11EdgeS001G025082P03AtanDown := by
  have hBridge1 : q11EdgeS001G025082P03AtanRatio = N3.frac (35981752381250000000) (556075068671394844551) := rfl
  have hInt2 : 0 < (556075068671394844551 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (71145709203 : Int) * 556075068671394844551 ≤ (35981752381250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207838466781164897147 rfl
  have hInt4 : (35981752381250000000 : Int) * 1099511627776 < ((71145709203 : Int)+1) * 556075068671394844551 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348236601890229947403 rfl
  have hBridge5 : (rdn q11EdgeS001G025082P03AtanRatio) = N3.frac (71145709203) 1099511627776 := root129_rdn_cert (71145709203 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082P03AtanDown = N3.frac (71145709203) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71145709203 : Int) * 1099511627776 = (71145709203 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G025082P03AtanRatio) = q11EdgeS001G025082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G025082P03AtanUp_exact : rup q11EdgeS001G025082P03AtanRatio = q11EdgeS001G025082P03AtanUp := by
  have hBridge1 : q11EdgeS001G025082P03AtanRatio = N3.frac (35981752381250000000) (556075068671394844551) := rfl
  have hInt2 : 0 < (556075068671394844551 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((71145709204 : Int)-1) * 556075068671394844551 < (35981752381250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207838466781164897146 rfl
  have hInt4 : (35981752381250000000 : Int) * 1099511627776 ≤ (71145709204 : Int) * 556075068671394844551 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 348236601890229947404 rfl
  have hBridge5 : (rup q11EdgeS001G025082P03AtanRatio) = N3.frac (71145709204) 1099511627776 := root129_rup_cert (71145709204 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082P03AtanUp = N3.frac (17786427301) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71145709204 : Int) * 274877906944 = (17786427301 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G025082P03AtanRatio) = q11EdgeS001G025082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G025082P03AtanH0 : Rat := ((992782170273754566699033534927412373982742613320019465792180906617085795903995151778931237850560862989133989481475971408197 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G025082P03AtanH1 : Rat := ((820295271634537986528857843447935837617708386429416792008915471634087691381892880834150112987331721 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G025082P03AtanH2 : Rat := ((135641670923633834600894163511824852894384702413880774243281234210584115957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G025082P03AtanH3 : Rat := ((16024343908522592359806894430991438916945568767351 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G025082P03AtanH4 : Rat := ((13252628608318940371711055 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G025082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082P03AtanP1 : Rat := ((5061711937997838895209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G025082P03AtanP2 : Rat := ((25620927743269838064160257280457917683153681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G025082P03AtanP3 : Rat := ((129685755820688968974990938956599005146039698369764830960001614329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G025082P03AtanP4 : Rat := ((656431938425854077137394712090673744949271880009070843075969078082640194983905863849761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G025082P03AtanP5 : Rat := ((3322669379213207891885226150163067725995339458792989651173508143327324139557071782097228999016559287798695049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G025082P03AtanP6 : Rat := ((16818395262783362796916935870724548383117886779841028784707333001407767151570786076885271960595687177117833649779597654286058120241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G025082P03AtanH6_exact : hsum (-q11EdgeS001G025082P03AtanDown ^ 2) 6 0 = q11EdgeS001G025082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G025082P03AtanDown = N3.frac (71145709203) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71145709203 : Int) * (71145709203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5061711937997838895209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanDown) = N3.frac (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P03AtanDown ^ 2) = (q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanDown) := pow_two q11EdgeS001G025082P03AtanDown
  have hBridge8 : (q11EdgeS001G025082P03AtanDown ^ 2) = N3.frac (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P03AtanDown ^ 2)) = N3.frac (-5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G025082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G025082P03AtanH5_exact : hsum (-q11EdgeS001G025082P03AtanDown ^ 2) 5 1 = q11EdgeS001G025082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G025082P03AtanDown = N3.frac (71145709203) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71145709203 : Int) * (71145709203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5061711937997838895209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanDown) = N3.frac (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P03AtanDown ^ 2) = (q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanDown) := pow_two q11EdgeS001G025082P03AtanDown
  have hBridge8 : (q11EdgeS001G025082P03AtanDown ^ 2) = N3.frac (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P03AtanDown ^ 2)) = N3.frac (-5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5061711937997838895209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P03AtanDown ^ 2)) * q11EdgeS001G025082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082P03AtanDown ^ 2)) * q11EdgeS001G025082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082P03AtanDown ^ 2)) * q11EdgeS001G025082P03AtanH6)) = q11EdgeS001G025082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P03AtanDown ^ 2) 5 0 q11EdgeS001G025082P03AtanH6 q11EdgeS001G025082P03AtanH5 q11EdgeS001G025082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c690894be9157de1 : q11EdgeS001G025082P03AtanH4 = N3.frac (13252628608318940371711055) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G025082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P03AtanH4_exact : hsum (-q11EdgeS001G025082P03AtanDown ^ 2) 4 2 = q11EdgeS001G025082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G025082P03AtanDown = N3.frac (71145709203) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71145709203 : Int) * (71145709203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5061711937997838895209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanDown) = N3.frac (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P03AtanDown ^ 2) = (q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanDown) := pow_two q11EdgeS001G025082P03AtanDown
  have hBridge8 : (q11EdgeS001G025082P03AtanDown ^ 2) = N3.frac (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P03AtanDown ^ 2)) = N3.frac (-5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P03AtanH4 = N3.frac (13252628608318940371711055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c690894be9157de1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5061711937997838895209 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5061711937997838895209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P03AtanDown ^ 2)) * q11EdgeS001G025082P03AtanH5) = N3.frac (-5061711937997838895209) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5061711937997838895209 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13252628608318940371711055 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082P03AtanDown ^ 2)) * q11EdgeS001G025082P03AtanH5)) = N3.frac (13252628608318940371711055) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13252628608318940371711055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13252628608318940371711055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082P03AtanDown ^ 2)) * q11EdgeS001G025082P03AtanH5)) = q11EdgeS001G025082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P03AtanDown ^ 2) 4 1 q11EdgeS001G025082P03AtanH5 q11EdgeS001G025082P03AtanH4 q11EdgeS001G025082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_83c64feb0db0a276 : q11EdgeS001G025082P03AtanH3 = N3.frac (16024343908522592359806894430991438916945568767351) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G025082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P03AtanH3_exact : hsum (-q11EdgeS001G025082P03AtanDown ^ 2) 3 3 = q11EdgeS001G025082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G025082P03AtanDown = N3.frac (71145709203) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71145709203 : Int) * (71145709203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5061711937997838895209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanDown) = N3.frac (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P03AtanDown ^ 2) = (q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanDown) := pow_two q11EdgeS001G025082P03AtanDown
  have hBridge8 : (q11EdgeS001G025082P03AtanDown ^ 2) = N3.frac (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P03AtanDown ^ 2)) = N3.frac (-5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P03AtanH3 = N3.frac (16024343908522592359806894430991438916945568767351) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_83c64feb0db0a276
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P03AtanH4 = N3.frac (13252628608318940371711055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c690894be9157de1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5061711937997838895209 : Int) * (13252628608318940371711055 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-7453443159619962919091246983953471324241315055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P03AtanDown ^ 2)) * q11EdgeS001G025082P03AtanH4) = N3.frac (-7453443159619962919091246983953471324241315055) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-7453443159619962919091246983953471324241315055 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16024343908522592359806894430991438916945568767351 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082P03AtanDown ^ 2)) * q11EdgeS001G025082P03AtanH4)) = N3.frac (16024343908522592359806894430991438916945568767351) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16024343908522592359806894430991438916945568767351 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16024343908522592359806894430991438916945568767351 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082P03AtanDown ^ 2)) * q11EdgeS001G025082P03AtanH4)) = q11EdgeS001G025082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P03AtanDown ^ 2) 3 2 q11EdgeS001G025082P03AtanH4 q11EdgeS001G025082P03AtanH3 q11EdgeS001G025082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e6cb653961d18366 : q11EdgeS001G025082P03AtanH2 = N3.frac (135641670923633834600894163511824852894384702413880774243281234210584115957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G025082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P03AtanH2_exact : hsum (-q11EdgeS001G025082P03AtanDown ^ 2) 2 4 = q11EdgeS001G025082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G025082P03AtanDown = N3.frac (71145709203) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71145709203 : Int) * (71145709203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5061711937997838895209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanDown) = N3.frac (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P03AtanDown ^ 2) = (q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanDown) := pow_two q11EdgeS001G025082P03AtanDown
  have hBridge8 : (q11EdgeS001G025082P03AtanDown ^ 2) = N3.frac (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P03AtanDown ^ 2)) = N3.frac (-5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P03AtanH2 = N3.frac (135641670923633834600894163511824852894384702413880774243281234210584115957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e6cb653961d18366
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P03AtanH3 = N3.frac (16024343908522592359806894430991438916945568767351) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_83c64feb0db0a276
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5061711937997838895209 : Int) * (16024343908522592359806894430991438916945568767351 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-81110612860351755403948809075974564866311529108377106416488657789521359 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P03AtanDown ^ 2)) * q11EdgeS001G025082P03AtanH3) = N3.frac (-81110612860351755403948809075974564866311529108377106416488657789521359) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-81110612860351755403948809075974564866311529108377106416488657789521359 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135641670923633834600894163511824852894384702413880774243281234210584115957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082P03AtanDown ^ 2)) * q11EdgeS001G025082P03AtanH3)) = N3.frac (135641670923633834600894163511824852894384702413880774243281234210584115957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135641670923633834600894163511824852894384702413880774243281234210584115957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135641670923633834600894163511824852894384702413880774243281234210584115957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082P03AtanDown ^ 2)) * q11EdgeS001G025082P03AtanH3)) = q11EdgeS001G025082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P03AtanDown ^ 2) 2 3 q11EdgeS001G025082P03AtanH3 q11EdgeS001G025082P03AtanH2 q11EdgeS001G025082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b004785ff561e6af : q11EdgeS001G025082P03AtanH1 = N3.frac (820295271634537986528857843447935837617708386429416792008915471634087691381892880834150112987331721) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G025082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P03AtanH1_exact : hsum (-q11EdgeS001G025082P03AtanDown ^ 2) 1 5 = q11EdgeS001G025082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G025082P03AtanDown = N3.frac (71145709203) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71145709203 : Int) * (71145709203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5061711937997838895209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanDown) = N3.frac (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P03AtanDown ^ 2) = (q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanDown) := pow_two q11EdgeS001G025082P03AtanDown
  have hBridge8 : (q11EdgeS001G025082P03AtanDown ^ 2) = N3.frac (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P03AtanDown ^ 2)) = N3.frac (-5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P03AtanH1 = N3.frac (820295271634537986528857843447935837617708386429416792008915471634087691381892880834150112987331721) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b004785ff561e6af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P03AtanH2 = N3.frac (135641670923633834600894163511824852894384702413880774243281234210584115957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e6cb653961d18366
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5061711937997838895209 : Int) * (135641670923633834600894163511824852894384702413880774243281234210584115957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-686579065004131731075171142447242168110951559298174806898515792488967681217910308230096827750013 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P03AtanDown ^ 2)) * q11EdgeS001G025082P03AtanH2) = N3.frac (-686579065004131731075171142447242168110951559298174806898515792488967681217910308230096827750013) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-686579065004131731075171142447242168110951559298174806898515792488967681217910308230096827750013 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820295271634537986528857843447935837617708386429416792008915471634087691381892880834150112987331721 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082P03AtanDown ^ 2)) * q11EdgeS001G025082P03AtanH2)) = N3.frac (820295271634537986528857843447935837617708386429416792008915471634087691381892880834150112987331721) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820295271634537986528857843447935837617708386429416792008915471634087691381892880834150112987331721 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820295271634537986528857843447935837617708386429416792008915471634087691381892880834150112987331721 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082P03AtanDown ^ 2)) * q11EdgeS001G025082P03AtanH2)) = q11EdgeS001G025082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P03AtanDown ^ 2) 1 4 q11EdgeS001G025082P03AtanH2 q11EdgeS001G025082P03AtanH1 q11EdgeS001G025082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7dc99cc09cd37d8c : q11EdgeS001G025082P03AtanH0 = N3.frac (992782170273754566699033534927412373982742613320019465792180906617085795903995151778931237850560862989133989481475971408197) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G025082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P03AtanH0_exact : hsum (-q11EdgeS001G025082P03AtanDown ^ 2) 0 6 = q11EdgeS001G025082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G025082P03AtanDown = N3.frac (71145709203) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71145709203 : Int) * (71145709203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5061711937997838895209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanDown) = N3.frac (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P03AtanDown ^ 2) = (q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanDown) := pow_two q11EdgeS001G025082P03AtanDown
  have hBridge8 : (q11EdgeS001G025082P03AtanDown ^ 2) = N3.frac (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P03AtanDown ^ 2)) = N3.frac (-5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P03AtanH0 = N3.frac (992782170273754566699033534927412373982742613320019465792180906617085795903995151778931237850560862989133989481475971408197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7dc99cc09cd37d8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P03AtanH1 = N3.frac (820295271634537986528857843447935837617708386429416792008915471634087691381892880834150112987331721) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b004785ff561e6af
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5061711937997838895209 : Int) * (820295271634537986528857843447935837617708386429416792008915471634087691381892880834150112987331721 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1384032789705240318495346293747197634194116919231586647622945651063538572488708153482223162292202113688731728031813541563 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P03AtanDown ^ 2)) * q11EdgeS001G025082P03AtanH1) = N3.frac (-1384032789705240318495346293747197634194116919231586647622945651063538572488708153482223162292202113688731728031813541563) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1384032789705240318495346293747197634194116919231586647622945651063538572488708153482223162292202113688731728031813541563 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992782170273754566699033534927412373982742613320019465792180906617085795903995151778931237850560862989133989481475971408197 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082P03AtanDown ^ 2)) * q11EdgeS001G025082P03AtanH1)) = N3.frac (992782170273754566699033534927412373982742613320019465792180906617085795903995151778931237850560862989133989481475971408197) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992782170273754566699033534927412373982742613320019465792180906617085795903995151778931237850560862989133989481475971408197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992782170273754566699033534927412373982742613320019465792180906617085795903995151778931237850560862989133989481475971408197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082P03AtanDown ^ 2)) * q11EdgeS001G025082P03AtanH1)) = q11EdgeS001G025082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P03AtanDown ^ 2) 0 5 q11EdgeS001G025082P03AtanH1 q11EdgeS001G025082P03AtanH0 q11EdgeS001G025082P03AtanH1_exact hBridge33
theorem q11EdgeS001G025082P03AtanP0_exact : (q11EdgeS001G025082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G025082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G025082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_17e7f23018954c51 : q11EdgeS001G025082P03AtanP1 = N3.frac (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G025082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P03AtanP1_exact : (q11EdgeS001G025082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G025082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G025082P03AtanP1 = N3.frac (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_17e7f23018954c51
  have hBridge2 : q11EdgeS001G025082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082P03AtanDown = N3.frac (71145709203) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71145709203 : Int) * (71145709203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5061711937997838895209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanDown) = N3.frac (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P03AtanDown ^ 2) = (q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanDown) := pow_two q11EdgeS001G025082P03AtanDown
  have hBridge10 : (q11EdgeS001G025082P03AtanDown ^ 2) = N3.frac (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5061711937997838895209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5061711937997838895209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P03AtanP0 * (q11EdgeS001G025082P03AtanDown ^ 2)) = N3.frac (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5061711937997838895209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5061711937997838895209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P03AtanP0 * (q11EdgeS001G025082P03AtanDown ^ 2)) = q11EdgeS001G025082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P03AtanDown ^ 2) 0 q11EdgeS001G025082P03AtanP0 q11EdgeS001G025082P03AtanP1 q11EdgeS001G025082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_89bd8b6aba4e2967 : q11EdgeS001G025082P03AtanP2 = N3.frac (25620927743269838064160257280457917683153681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G025082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P03AtanP2_exact : (q11EdgeS001G025082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G025082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G025082P03AtanP2 = N3.frac (25620927743269838064160257280457917683153681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_89bd8b6aba4e2967
  have hBridge2 : q11EdgeS001G025082P03AtanP1 = N3.frac (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_17e7f23018954c51
  have hBridge3 : q11EdgeS001G025082P03AtanDown = N3.frac (71145709203) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71145709203 : Int) * (71145709203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5061711937997838895209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanDown) = N3.frac (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P03AtanDown ^ 2) = (q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanDown) := pow_two q11EdgeS001G025082P03AtanDown
  have hBridge10 : (q11EdgeS001G025082P03AtanDown ^ 2) = N3.frac (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5061711937997838895209 : Int) * (5061711937997838895209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (25620927743269838064160257280457917683153681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P03AtanP1 * (q11EdgeS001G025082P03AtanDown ^ 2)) = N3.frac (25620927743269838064160257280457917683153681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25620927743269838064160257280457917683153681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (25620927743269838064160257280457917683153681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P03AtanP1 * (q11EdgeS001G025082P03AtanDown ^ 2)) = q11EdgeS001G025082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P03AtanDown ^ 2) 1 q11EdgeS001G025082P03AtanP1 q11EdgeS001G025082P03AtanP2 q11EdgeS001G025082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_58c12af96a2598ec : q11EdgeS001G025082P03AtanP3 = N3.frac (129685755820688968974990938956599005146039698369764830960001614329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G025082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P03AtanP3_exact : (q11EdgeS001G025082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G025082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G025082P03AtanP3 = N3.frac (129685755820688968974990938956599005146039698369764830960001614329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_58c12af96a2598ec
  have hBridge2 : q11EdgeS001G025082P03AtanP2 = N3.frac (25620927743269838064160257280457917683153681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_89bd8b6aba4e2967
  have hBridge3 : q11EdgeS001G025082P03AtanDown = N3.frac (71145709203) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71145709203 : Int) * (71145709203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5061711937997838895209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanDown) = N3.frac (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P03AtanDown ^ 2) = (q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanDown) := pow_two q11EdgeS001G025082P03AtanDown
  have hBridge10 : (q11EdgeS001G025082P03AtanDown ^ 2) = N3.frac (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25620927743269838064160257280457917683153681 : Int) * (5061711937997838895209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (129685755820688968974990938956599005146039698369764830960001614329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P03AtanP2 * (q11EdgeS001G025082P03AtanDown ^ 2)) = N3.frac (129685755820688968974990938956599005146039698369764830960001614329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129685755820688968974990938956599005146039698369764830960001614329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (129685755820688968974990938956599005146039698369764830960001614329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P03AtanP2 * (q11EdgeS001G025082P03AtanDown ^ 2)) = q11EdgeS001G025082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P03AtanDown ^ 2) 2 q11EdgeS001G025082P03AtanP2 q11EdgeS001G025082P03AtanP3 q11EdgeS001G025082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_aaacbcccc3130dda : q11EdgeS001G025082P03AtanP4 = N3.frac (656431938425854077137394712090673744949271880009070843075969078082640194983905863849761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G025082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P03AtanP4_exact : (q11EdgeS001G025082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G025082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G025082P03AtanP4 = N3.frac (656431938425854077137394712090673744949271880009070843075969078082640194983905863849761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aaacbcccc3130dda
  have hBridge2 : q11EdgeS001G025082P03AtanP3 = N3.frac (129685755820688968974990938956599005146039698369764830960001614329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_58c12af96a2598ec
  have hBridge3 : q11EdgeS001G025082P03AtanDown = N3.frac (71145709203) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71145709203 : Int) * (71145709203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5061711937997838895209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanDown) = N3.frac (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P03AtanDown ^ 2) = (q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanDown) := pow_two q11EdgeS001G025082P03AtanDown
  have hBridge10 : (q11EdgeS001G025082P03AtanDown ^ 2) = N3.frac (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (129685755820688968974990938956599005146039698369764830960001614329 : Int) * (5061711937997838895209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (656431938425854077137394712090673744949271880009070843075969078082640194983905863849761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P03AtanP3 * (q11EdgeS001G025082P03AtanDown ^ 2)) = N3.frac (656431938425854077137394712090673744949271880009070843075969078082640194983905863849761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (656431938425854077137394712090673744949271880009070843075969078082640194983905863849761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (656431938425854077137394712090673744949271880009070843075969078082640194983905863849761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P03AtanP3 * (q11EdgeS001G025082P03AtanDown ^ 2)) = q11EdgeS001G025082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P03AtanDown ^ 2) 3 q11EdgeS001G025082P03AtanP3 q11EdgeS001G025082P03AtanP4 q11EdgeS001G025082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3b6732d618fa5fd0 : q11EdgeS001G025082P03AtanP5 = N3.frac (3322669379213207891885226150163067725995339458792989651173508143327324139557071782097228999016559287798695049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G025082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P03AtanP5_exact : (q11EdgeS001G025082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G025082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G025082P03AtanP5 = N3.frac (3322669379213207891885226150163067725995339458792989651173508143327324139557071782097228999016559287798695049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3b6732d618fa5fd0
  have hBridge2 : q11EdgeS001G025082P03AtanP4 = N3.frac (656431938425854077137394712090673744949271880009070843075969078082640194983905863849761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aaacbcccc3130dda
  have hBridge3 : q11EdgeS001G025082P03AtanDown = N3.frac (71145709203) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71145709203 : Int) * (71145709203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5061711937997838895209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanDown) = N3.frac (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P03AtanDown ^ 2) = (q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanDown) := pow_two q11EdgeS001G025082P03AtanDown
  have hBridge10 : (q11EdgeS001G025082P03AtanDown ^ 2) = N3.frac (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (656431938425854077137394712090673744949271880009070843075969078082640194983905863849761 : Int) * (5061711937997838895209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3322669379213207891885226150163067725995339458792989651173508143327324139557071782097228999016559287798695049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P03AtanP4 * (q11EdgeS001G025082P03AtanDown ^ 2)) = N3.frac (3322669379213207891885226150163067725995339458792989651173508143327324139557071782097228999016559287798695049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3322669379213207891885226150163067725995339458792989651173508143327324139557071782097228999016559287798695049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3322669379213207891885226150163067725995339458792989651173508143327324139557071782097228999016559287798695049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P03AtanP4 * (q11EdgeS001G025082P03AtanDown ^ 2)) = q11EdgeS001G025082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P03AtanDown ^ 2) 4 q11EdgeS001G025082P03AtanP4 q11EdgeS001G025082P03AtanP5 q11EdgeS001G025082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0b31e610e772a61b : q11EdgeS001G025082P03AtanP6 = N3.frac (16818395262783362796916935870724548383117886779841028784707333001407767151570786076885271960595687177117833649779597654286058120241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G025082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P03AtanP6_exact : (q11EdgeS001G025082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G025082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G025082P03AtanP6 = N3.frac (16818395262783362796916935870724548383117886779841028784707333001407767151570786076885271960595687177117833649779597654286058120241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0b31e610e772a61b
  have hBridge2 : q11EdgeS001G025082P03AtanP5 = N3.frac (3322669379213207891885226150163067725995339458792989651173508143327324139557071782097228999016559287798695049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3b6732d618fa5fd0
  have hBridge3 : q11EdgeS001G025082P03AtanDown = N3.frac (71145709203) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71145709203 : Int) * (71145709203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5061711937997838895209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanDown) = N3.frac (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P03AtanDown ^ 2) = (q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanDown) := pow_two q11EdgeS001G025082P03AtanDown
  have hBridge10 : (q11EdgeS001G025082P03AtanDown ^ 2) = N3.frac (5061711937997838895209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3322669379213207891885226150163067725995339458792989651173508143327324139557071782097228999016559287798695049 : Int) * (5061711937997838895209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (16818395262783362796916935870724548383117886779841028784707333001407767151570786076885271960595687177117833649779597654286058120241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P03AtanP5 * (q11EdgeS001G025082P03AtanDown ^ 2)) = N3.frac (16818395262783362796916935870724548383117886779841028784707333001407767151570786076885271960595687177117833649779597654286058120241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16818395262783362796916935870724548383117886779841028784707333001407767151570786076885271960595687177117833649779597654286058120241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (16818395262783362796916935870724548383117886779841028784707333001407767151570786076885271960595687177117833649779597654286058120241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P03AtanP5 * (q11EdgeS001G025082P03AtanDown ^ 2)) = q11EdgeS001G025082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P03AtanDown ^ 2) 5 q11EdgeS001G025082P03AtanP5 q11EdgeS001G025082P03AtanP6 q11EdgeS001G025082P03AtanP5_exact hBridge19
def q11EdgeS001G025082P03AtanSeries : QI := ⟨((1110058041390558914969254092869908065956090448107091831141489472238596500647280594620276706349292335789255511981369102774639091129678275951440058131655113033053 : Rat) / (5005 * 2 ^ 520)), ((1110058041406184187812212776853354370735024836830970102528463278813542274788319108651557004494888057909672643922058647134540085938767803785864447863318689364643 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G025082P03AtanShifted : QI := ⟨((1110058041390558914969254092869908065956090448107091831141489472238596500647280594620276706349292335789255511981369102774639091129678275951440058131655113033053 : Rat) / (5005 * 2 ^ 520)), ((1110058041406184187812212776853354370735024836830970102528463278813542274788319108651557004494888057909672643922058647134540085938767803785864447863318689364643 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G025082P03AtanPositive : QI := ⟨((493524500422936084743337505187237402994616075921664995195349000083941950432605542549542751019159059044600343915466139558224454084714529636517021215847043424013352779665093673 : Rat) / (95462799072265625 * 2 ^ 520)), ((493524500423234113172919232495621927508578734278758504946059632708911220815984272142139556729529292455866683397668020861612180199090129155686139689024190923809167914266545111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G025082P03AtanValue : QI := ⟨((828031081391 : Rat) / 549755813888), ((51751942587 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_72c904b54b62fd27 : q11EdgeS001G025082P03AtanSeries.lo = N3.frac (1110058041390558914969254092869908065956090448107091831141489472238596500647280594620276706349292335789255511981369102774639091129678275951440058131655113033053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a08332b675e8d5d5 : q11EdgeS001G025082P03AtanSeries.hi = N3.frac (1110058041406184187812212776853354370735024836830970102528463278813542274788319108651557004494888057909672643922058647134540085938767803785864447863318689364643) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P03AtanSeries_exact : atser q11EdgeS001G025082P03AtanRatio = q11EdgeS001G025082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G025082P03AtanRatio q11EdgeS001G025082P03AtanDown q11EdgeS001G025082P03AtanUp q11EdgeS001G025082P03AtanH0 q11EdgeS001G025082P03AtanP6 q11EdgeS001G025082P03AtanSeries
    q11EdgeS001G025082P03AtanDown_exact q11EdgeS001G025082P03AtanUp_exact q11EdgeS001G025082P03AtanH0_exact q11EdgeS001G025082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P03AtanDown = N3.frac (71145709203) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G025082P03AtanUp = N3.frac (17786427301) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G025082P03AtanH0 = N3.frac (992782170273754566699033534927412373982742613320019465792180906617085795903995151778931237850560862989133989481475971408197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7dc99cc09cd37d8c
  have hBridge7 : q11EdgeS001G025082P03AtanP6 = N3.frac (16818395262783362796916935870724548383117886779841028784707333001407767151570786076885271960595687177117833649779597654286058120241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0b31e610e772a61b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (71145709203 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71145709203 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G025082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (71145709203 : Int) * (992782170273754566699033534927412373982742613320019465792180906617085795903995151778931237850560862989133989481475971408197 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (70632191588219773305362707497090824472640088907662379291549908813348084506687447574385689990248829928677652164452350217039526172536991 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanH0) = N3.frac (70632191588219773305362707497090824472640088907662379291549908813348084506687447574385689990248829928677652164452350217039526172536991) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (71145709203 : Int) * (16818395262783362796916935870724548383117886779841028784707333001407767151570786076885271960595687177117833649779597654286058120241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1196556658627097897935901064404368320178809007306447916485140407179842191391190770896200758902110434559181348512547399754176817599822994277923 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanP6) = N3.frac (1196556658627097897935901064404368320178809007306447916485140407179842191391190770896200758902110434559181348512547399754176817599822994277923) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1196556658627097897935901064404368320178809007306447916485140407179842191391190770896200758902110434559181348512547399754176817599822994277923 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1196556658627097897935901064404368320178809007306447916485140407179842191391190770896200758902110434559181348512547399754176817599822994277923 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanP6) / (13 : Rat)) = N3.frac (1196556658627097897935901064404368320178809007306447916485140407179842191391190770896200758902110434559181348512547399754176817599822994277923) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((70632191588219773305362707497090824472640088907662379291549908813348084506687447574385689990248829928677652164452350217039526172536991 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1196556658627097897935901064404368320178809007306447916485140407179842191391190770896200758902110434559181348512547399754176817599822994277923 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1110058041390558914969254092869908065956090448107091831141489472238596500647280594620276706349292335789255511981369102774639091129678275951440058131655113033053 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanH0) - ((q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanP6) / (13 : Rat))) = N3.frac (1110058041390558914969254092869908065956090448107091831141489472238596500647280594620276706349292335789255511981369102774639091129678275951440058131655113033053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((70632191588219773305362707497090824472640088907662379291549908813348084506687447574385689990248829928677652164452350217039526172536991 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1196556658627097897935901064404368320178809007306447916485140407179842191391190770896200758902110434559181348512547399754176817599822994277923 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1110058041390559836317881235735289476599910039470698368824425098203492194205394123098764077566185925863839866606403713344277445791176086667589609995360707033763 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanH0) + ((q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanP6) / (13 : Rat))) = N3.frac (1110058041390559836317881235735289476599910039470698368824425098203492194205394123098764077566185925863839866606403713344277445791176086667589609995360707033763) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17786427301 : Int) * 1099511627776 - (71145709203 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G025082P03AtanUp - q11EdgeS001G025082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1110058041390559836317881235735289476599910039470698368824425098203492194205394123098764077566185925863839866606403713344277445791176086667589609995360707033763 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1110058041406184187812212776853354370735024836830970102528463278813542274788319108651557004494888057909672643922058647134540085938767803785864447863318689364643 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanH0) + ((q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G025082P03AtanUp - q11EdgeS001G025082P03AtanDown)) = N3.frac (1110058041406184187812212776853354370735024836830970102528463278813542274788319108651557004494888057909672643922058647134540085938767803785864447863318689364643) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G025082P03AtanSeries.lo = N3.frac (1110058041390558914969254092869908065956090448107091831141489472238596500647280594620276706349292335789255511981369102774639091129678275951440058131655113033053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72c904b54b62fd27
  have hBridge52 : q11EdgeS001G025082P03AtanSeries.hi = N3.frac (1110058041406184187812212776853354370735024836830970102528463278813542274788319108651557004494888057909672643922058647134540085938767803785864447863318689364643) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a08332b675e8d5d5
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1110058041390558914969254092869908065956090448107091831141489472238596500647280594620276706349292335789255511981369102774639091129678275951440058131655113033053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1110058041390558914969254092869908065956090448107091831141489472238596500647280594620276706349292335789255511981369102774639091129678275951440058131655113033053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanH0) - ((q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanP6) / (13 : Rat))) = q11EdgeS001G025082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1110058041406184187812212776853354370735024836830970102528463278813542274788319108651557004494888057909672643922058647134540085938767803785864447863318689364643 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1110058041406184187812212776853354370735024836830970102528463278813542274788319108651557004494888057909672643922058647134540085938767803785864447863318689364643 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanH0) + ((q11EdgeS001G025082P03AtanDown * q11EdgeS001G025082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G025082P03AtanUp - q11EdgeS001G025082P03AtanDown)) = q11EdgeS001G025082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4f0cee3a02ee8d88 : q11EdgeS001G025082P03AtanShifted.lo = N3.frac (1110058041390558914969254092869908065956090448107091831141489472238596500647280594620276706349292335789255511981369102774639091129678275951440058131655113033053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_865f51ccea10632c : q11EdgeS001G025082P03AtanShifted.hi = N3.frac (1110058041406184187812212776853354370735024836830970102528463278813542274788319108651557004494888057909672643922058647134540085938767803785864447863318689364643) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P03AtanShifted_exact : atanS q11EdgeS001G025082P03AtanReduced = q11EdgeS001G025082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G025082P03AtanReduced q11EdgeS001G025082P03AtanRatio q11EdgeS001G025082P03AtanIndex q11EdgeS001G025082P03AtanSeries q11EdgeS001G025082P03AtanShifted
    q11EdgeS001G025082P03AtanIndex_exact q11EdgeS001G025082P03AtanRatio_exact q11EdgeS001G025082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P03AtanSeries.lo = N3.frac (1110058041390558914969254092869908065956090448107091831141489472238596500647280594620276706349292335789255511981369102774639091129678275951440058131655113033053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72c904b54b62fd27
  have hBridge5 : q11EdgeS001G025082P03AtanSeries.hi = N3.frac (1110058041406184187812212776853354370735024836830970102528463278813542274788319108651557004494888057909672643922058647134540085938767803785864447863318689364643) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a08332b675e8d5d5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1110058041390558914969254092869908065956090448107091831141489472238596500647280594620276706349292335789255511981369102774639091129678275951440058131655113033053 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1110058041390558914969254092869908065956090448107091831141489472238596500647280594620276706349292335789255511981369102774639091129678275951440058131655113033053 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G025082P03AtanSeries.lo) = N3.frac (1110058041390558914969254092869908065956090448107091831141489472238596500647280594620276706349292335789255511981369102774639091129678275951440058131655113033053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1110058041406184187812212776853354370735024836830970102528463278813542274788319108651557004494888057909672643922058647134540085938767803785864447863318689364643 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1110058041406184187812212776853354370735024836830970102528463278813542274788319108651557004494888057909672643922058647134540085938767803785864447863318689364643 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G025082P03AtanSeries.hi) = N3.frac (1110058041406184187812212776853354370735024836830970102528463278813542274788319108651557004494888057909672643922058647134540085938767803785864447863318689364643) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G025082P03AtanShifted.lo = N3.frac (1110058041390558914969254092869908065956090448107091831141489472238596500647280594620276706349292335789255511981369102774639091129678275951440058131655113033053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f0cee3a02ee8d88
  have hBridge17 : q11EdgeS001G025082P03AtanShifted.hi = N3.frac (1110058041406184187812212776853354370735024836830970102528463278813542274788319108651557004494888057909672643922058647134540085938767803785864447863318689364643) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_865f51ccea10632c
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1110058041390558914969254092869908065956090448107091831141489472238596500647280594620276706349292335789255511981369102774639091129678275951440058131655113033053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1110058041390558914969254092869908065956090448107091831141489472238596500647280594620276706349292335789255511981369102774639091129678275951440058131655113033053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G025082P03AtanSeries.lo) = q11EdgeS001G025082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1110058041406184187812212776853354370735024836830970102528463278813542274788319108651557004494888057909672643922058647134540085938767803785864447863318689364643 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1110058041406184187812212776853354370735024836830970102528463278813542274788319108651557004494888057909672643922058647134540085938767803785864447863318689364643 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G025082P03AtanSeries.hi) = q11EdgeS001G025082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G025082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9304f476a16ad95c : q11EdgeS001G025082P03AtanPositive.lo = N3.frac (493524500422936084743337505187237402994616075921664995195349000083941950432605542549542751019159059044600343915466139558224454084714529636517021215847043424013352779665093673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0ff6b9dc6b1be528 : q11EdgeS001G025082P03AtanPositive.hi = N3.frac (493524500423234113172919232495621927508578734278758504946059632708911220815984272142139556729529292455866683397668020861612180199090129155686139689024190923809167914266545111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P03AtanPositive_exact : atanP q11EdgeS001G025082P03AtanMagnitude = q11EdgeS001G025082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G025082P03AtanMagnitude q11EdgeS001G025082P03AtanReduced q11EdgeS001G025082P03AtanShifted q11EdgeS001G025082P03AtanPositive
    q11EdgeS001G025082P03AtanReduced_exact q11EdgeS001G025082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P03AtanMagnitude = N3.frac (556075068671394844551) (35981752381250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (35981752381250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35981752381249999999 rfl
  have hInt7 : (1 : Int) * 35981752381250000000 < (556075068671394844551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 520093316290144844550 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G025082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G025082P03AtanShifted.lo = N3.frac (1110058041390558914969254092869908065956090448107091831141489472238596500647280594620276706349292335789255511981369102774639091129678275951440058131655113033053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f0cee3a02ee8d88
  have hBridge24 : q11EdgeS001G025082P03AtanShifted.hi = N3.frac (1110058041406184187812212776853354370735024836830970102528463278813542274788319108651557004494888057909672643922058647134540085938767803785864447863318689364643) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_865f51ccea10632c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1110058041406184187812212776853354370735024836830970102528463278813542274788319108651557004494888057909672643922058647134540085938767803785864447863318689364643 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (493524500422936084743337505187237402994616075921664995195349000083941950432605542549542751019159059044600343915466139558224454084714529636517021215847043424013352779665093673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082P03AtanShifted.hi) = N3.frac (493524500422936084743337505187237402994616075921664995195349000083941950432605542549542751019159059044600343915466139558224454084714529636517021215847043424013352779665093673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1110058041390558914969254092869908065956090448107091831141489472238596500647280594620276706349292335789255511981369102774639091129678275951440058131655113033053 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (493524500423234113172919232495621927508578734278758504946059632708911220815984272142139556729529292455866683397668020861612180199090129155686139689024190923809167914266545111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082P03AtanShifted.lo) = N3.frac (493524500423234113172919232495621927508578734278758504946059632708911220815984272142139556729529292455866683397668020861612180199090129155686139689024190923809167914266545111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G025082P03AtanPositive.lo = N3.frac (493524500422936084743337505187237402994616075921664995195349000083941950432605542549542751019159059044600343915466139558224454084714529636517021215847043424013352779665093673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9304f476a16ad95c
  have hBridge46 : q11EdgeS001G025082P03AtanPositive.hi = N3.frac (493524500423234113172919232495621927508578734278758504946059632708911220815984272142139556729529292455866683397668020861612180199090129155686139689024190923809167914266545111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ff6b9dc6b1be528
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (493524500422936084743337505187237402994616075921664995195349000083941950432605542549542751019159059044600343915466139558224454084714529636517021215847043424013352779665093673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (493524500422936084743337505187237402994616075921664995195349000083941950432605542549542751019159059044600343915466139558224454084714529636517021215847043424013352779665093673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082P03AtanShifted.hi) = q11EdgeS001G025082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (493524500423234113172919232495621927508578734278758504946059632708911220815984272142139556729529292455866683397668020861612180199090129155686139689024190923809167914266545111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (493524500423234113172919232495621927508578734278758504946059632708911220815984272142139556729529292455866683397668020861612180199090129155686139689024190923809167914266545111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082P03AtanShifted.lo) = q11EdgeS001G025082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G025082P03AtanValue_exact : atanI q11EdgeS001G025082P03AtanArgument = q11EdgeS001G025082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G025082P03AtanArgument q11EdgeS001G025082P03AtanMagnitude q11EdgeS001G025082P03AtanPositive q11EdgeS001G025082P03AtanValue
    q11EdgeS001G025082P03AtanMagnitude_exact q11EdgeS001G025082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P03AtanArgument = N3.frac (556075068671394844551) (35981752381250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (35981752381250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35981752381249999999 rfl
  have hInt7 : (0 : Int) * 35981752381250000000 ≤ (556075068671394844551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556075068671394844551 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G025082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082P03AtanPositive.lo = N3.frac (493524500422936084743337505187237402994616075921664995195349000083941950432605542549542751019159059044600343915466139558224454084714529636517021215847043424013352779665093673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9304f476a16ad95c
  have hBridge10 : q11EdgeS001G025082P03AtanPositive.hi = N3.frac (493524500423234113172919232495621927508578734278758504946059632708911220815984272142139556729529292455866683397668020861612180199090129155686139689024190923809167914266545111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ff6b9dc6b1be528
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1656062162782 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (493524500422936084743337505187237402994616075921664995195349000083941950432605542549542751019159059044600343915466139558224454084714529636517021215847043424013352779665093673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 108334729391660595875491732696188796829568743013949953463358201352810588178753290122704677361303978011903090462357323090664045540983861796187667656894478328901416527748661248 rfl
  have hInt13 : (493524500422936084743337505187237402994616075921664995195349000083941950432605542549542751019159059044600343915466139558224454084714529636517021215847043424013352779665093673 : Int) * 1099511627776 < ((1656062162782 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 219331670458743205312828555956253878307317125794960831963919264593612404841354632821110658880519028118900666618811440017358601839259266048450517954802059271098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G025082P03AtanPositive.lo) = N3.frac (1656062162782) 1099511627776 := root129_rdn_cert (1656062162782 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1656062162784 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (493524500423234113172919232495621927508578734278758504946059632708911220815984272142139556729529292455866683397668020861612180199090129155686139689024190923809167914266545111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 108354053274186778354791125318603851980737656453814818266774956614202144209700532646076682757995153433906825918567803259020379338261101425546723950143267007319828135344603135 rfl
  have hInt17 : (493524500423234113172919232495621927508578734278758504946059632708911220815984272142139556729529292455866683397668020861612180199090129155686139689024190923809167914266545111 : Int) * 1099511627776 ≤ (1656062162784 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 219312346576217022833529163333838823156148212355095967160502509332220848810407390297738653483827852696896931162600959849002268041982026419091461661553270592680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G025082P03AtanPositive.hi) = N3.frac (1656062162784) 1099511627776 := root129_rup_cert (1656062162784 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G025082P03AtanValue.lo = N3.frac (828031081391) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G025082P03AtanValue.hi = N3.frac (51751942587) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1656062162782 : Int) * 549755813888 = (828031081391 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G025082P03AtanPositive.lo) = q11EdgeS001G025082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1656062162784 : Int) * 34359738368 = (51751942587 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G025082P03AtanPositive.hi) = q11EdgeS001G025082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G025082P03 : EV := ⟨⟨((-159384254791 : Rat) / 274877906944), ((-318768509579 : Rat) / 549755813888)⟩, ⟨((633168097561 : Rat) / 1099511627776), ((1266336195127 : Rat) / 2199023255552)⟩, ⟨((828031081391 : Rat) / 549755813888), ((51751942587 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS001G025082P03AtU_exact : edge q11EdgeS001G025082P03U q11EdgeS001G025082Y = q11EdgeS001G025082P03 := by
  refine q11Edge082_exact q11EdgeS001G025082P03U q11EdgeS001G025082Y q11EdgeS001G025082P03LogArgument q11EdgeS001G025082P03AtanArgument q11EdgeS001G025082P03LogValue q11EdgeS001G025082P03AtanValue q11EdgeS001G025082P03
    q11EdgeS001G025082P03LogArgument_exact q11EdgeS001G025082P03AtanArgument_exact q11EdgeS001G025082P03LogValue_exact q11EdgeS001G025082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P03U = N3.frac (556075068671394844551) (313290030093659901250) := rfl
  have hBridge5 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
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
  have hInt17 : 0 < (313290030093659901250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313290030093659901249 rfl
  have hInt18 : (0 : Int) * 313290030093659901250 ≤ (556075068671394844551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556075068671394844551 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G025082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250632024074927921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250632024074927920 rfl
  have hInt22 : (0 : Int) * 250632024074927921 ≤ (28785401905000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28785401905000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G025082P03LogValue.lo = N3.frac (633168097561) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G025082P03LogValue.hi = N3.frac (1266336195127) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (633168097561 : Int) * (1099511627776 : Int) = (633168097561 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P03LogValue.lo) = N3.frac (633168097561) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1266336195127 : Int) * (2199023255552 : Int) = (1266336195127 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P03LogValue.hi) = N3.frac (1266336195127) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G025082P03AtanValue.lo = N3.frac (828031081391) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G025082P03AtanValue.hi = N3.frac (51751942587) (34359738368) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((633168097561 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-466343530215 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P03LogValue.lo) - (1 : Rat)) = N3.frac (-466343530215) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313290030093659901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (68893206190854404752145383424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (556075068671394844551 : Int) * (-466343530215 : Int) * (68893206190854404752145383424000 : Int) = (-51864402117753364319212899321693 : Int) * 313290030093659901250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P03LogValue.lo) - (1 : Rat))) = N3.frac (-51864402117753364319212899321693) (68893206190854404752145383424000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152912693464200148504543232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28785401905000000 : Int) * (828031081391 : Int) * (2152912693464200148504543232 : Int) = (372425116682370335153984375 : Int) * 250632024074927921 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G025082Y * q11EdgeS001G025082P03AtanValue.lo) = N3.frac (372425116682370335153984375) (2152912693464200148504543232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (68893206190854404752145383424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152912693464200148504543232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (68893206190854404752145383424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-51864402117753364319212899321693 : Int) * 2152912693464200148504543232 + (372425116682370335153984375 : Int) * 68893206190854404752145383424000) * (68893206190854404752145383424000 : Int) = (-39946798383917513594285399321693 : Int) * 68893206190854404752145383424000 * 2152912693464200148504543232 := rfl
  have hBridge57 : ((q11EdgeS001G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P03AtanValue.lo)) = N3.frac (-39946798383917513594285399321693) (68893206190854404752145383424000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1266336195127 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-932687060425 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P03LogValue.hi) - (1 : Rat)) = N3.frac (-932687060425) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313290030093659901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27557282476341761900858153369600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (556075068671394844551 : Int) * (-932687060425 : Int) * (27557282476341761900858153369600 : Int) = (-20745760846990130713950880759767 : Int) * 313290030093659901250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P03LogValue.hi) - (1 : Rat))) = N3.frac (-20745760846990130713950880759767) (27557282476341761900858153369600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (134557043341512509281533952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28785401905000000 : Int) * (51751942587 : Int) * (134557043341512509281533952 : Int) = (23276569792676256691171875 : Int) * 250632024074927921 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS001G025082Y * q11EdgeS001G025082P03AtanValue.hi) = N3.frac (23276569792676256691171875) (134557043341512509281533952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27557282476341761900858153369600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (134557043341512509281533952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27557282476341761900858153369600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-20745760846990130713950880759767 : Int) * 134557043341512509281533952 + (23276569792676256691171875 : Int) * 27557282476341761900858153369600) * (27557282476341761900858153369600 : Int) = (-15978719353450033343598880759767 : Int) * 27557282476341761900858153369600 * 134557043341512509281533952 := rfl
  have hBridge77 : ((q11EdgeS001G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P03AtanValue.hi)) = N3.frac (-15978719353450033343598880759767) (27557282476341761900858153369600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (68893206190854404752145383424000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-637537019164 : Int) * 68893206190854404752145383424000 ≤ (-39946798383917513594285399321693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27316532234976122395979239391232 rfl
  have hInt80 : (-39946798383917513594285399321693 : Int) * 1099511627776 < ((-637537019164 : Int)+1) * 68893206190854404752145383424000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41576673955878282356166144032767 rfl
  have hBridge81 : (rdn ((q11EdgeS001G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P03AtanValue.lo))) = N3.frac (-637537019164) 1099511627776 := root129_rdn_cert (-637537019164 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27557282476341761900858153369600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-637537019158 : Int)-1) * 27557282476341761900858153369600 < (-15978719353450033343598880759767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1752378117339489152893827678207 rfl
  have hInt84 : (-15978719353450033343598880759767 : Int) * 1099511627776 ≤ (-637537019158 : Int) * 27557282476341761900858153369600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25804904359002272747964325691392 rfl
  have hBridge85 : (rup ((q11EdgeS001G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P03AtanValue.hi))) = N3.frac (-637537019158) 1099511627776 := root129_rup_cert (-637537019158 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G025082P03.g.lo = N3.frac (-159384254791) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-637537019164 : Int) * 274877906944 = (-159384254791 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P03AtanValue.lo))) = q11EdgeS001G025082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G025082P03.g.hi = N3.frac (-318768509579) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-637537019158 : Int) * 549755813888 = (-318768509579 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P03AtanValue.hi))) = q11EdgeS001G025082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G025082P03.l.lo = N3.frac (633168097561) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (633168097561 : Int) * 1099511627776 = (633168097561 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P03LogValue.lo) = q11EdgeS001G025082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G025082P03.l.hi = N3.frac (1266336195127) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1266336195127 : Int) * 2199023255552 = (1266336195127 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P03LogValue.hi) = q11EdgeS001G025082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G025082P03.a.lo = N3.frac (828031081391) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (828031081391 : Int) * 549755813888 = (828031081391 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G025082P03AtanValue.lo = q11EdgeS001G025082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G025082P03.a.hi = N3.frac (51751942587) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (51751942587 : Int) * 34359738368 = (51751942587 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS001G025082P03AtanValue.hi = q11EdgeS001G025082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G025082P03_exact : edge (q11EdgeS001G025082X - pinnedEdge 3) q11EdgeS001G025082Y = q11EdgeS001G025082P03 := by
  rw [q11EdgeS001G025082P03U_exact]
  exact q11EdgeS001G025082P03AtU_exact

end Li2Lean.P0.Q11Data
end
